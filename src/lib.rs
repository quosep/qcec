//! Independent equivalence checking for the reversible subset of QCI circuits.
//!
//! Provides bounded exhaustive evaluation and a SAT-based CNF miter backend.

pub mod cnf;

use quosep_qci::{Circuit, Gate, Operation};
use thiserror::Error;

/// Limits for the bounded exhaustive backend.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckConfig {
    /// Maximum number of input assignments to enumerate.
    pub max_assignments: u64,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            max_assignments: 1 << 16,
        }
    }
}

/// Outcome of an equivalence check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EquivalenceStatus {
    /// Every computational-basis input was checked and produced equal outputs.
    Equivalent,
    /// A concrete input was found for which the outputs differ.
    NotEquivalent {
        input: u64,
        left_output: u64,
        right_output: u64,
    },
    /// The selected backend could not decide the question.
    Inconclusive { reason: String },
}

/// Result and basic accounting information for an equivalence check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EquivalenceResult {
    pub status: EquivalenceStatus,
    pub checked_assignments: u64,
}

impl EquivalenceResult {
    fn inconclusive(reason: impl Into<String>) -> Self {
        Self {
            status: EquivalenceStatus::Inconclusive {
                reason: reason.into(),
            },
            checked_assignments: 0,
        }
    }
}

/// Compare two circuits using a SAT-based output-difference miter.
///
/// SAT produces a concrete counterexample. UNSAT proves equivalence for the
/// supported reversible-permutation subset. Unsupported operations are
/// reported as inconclusive. The current result type stores counterexamples
/// in a `u64`, so circuits wider than 63 qubits are not yet reported here.
pub fn check_equivalence_sat(
    left: &Circuit,
    right: &Circuit,
) -> Result<EquivalenceResult, CheckError> {
    left.validate()?;
    right.validate()?;
    if left.num_qubits != right.num_qubits {
        return Err(CheckError::QubitCountMismatch {
            left: left.num_qubits,
            right: right.num_qubits,
        });
    }
    if left.num_qubits >= u64::BITS {
        return Ok(EquivalenceResult::inconclusive(
            "SAT counterexample reporting currently supports at most 63 qubits",
        ));
    }

    let miter = match cnf::encode_equivalence_miter(left, right) {
        Ok(miter) => miter,
        Err(cnf::CnfError::InvalidCircuit(error)) => {
            return Err(CheckError::InvalidCircuit(error));
        }
        Err(cnf::CnfError::QubitCountMismatch { left, right }) => {
            return Err(CheckError::QubitCountMismatch { left, right });
        }
        Err(error) => return Ok(EquivalenceResult::inconclusive(error.to_string())),
    };

    match cnf::solve_equivalence_miter(&miter) {
        Ok(None) => Ok(EquivalenceResult {
            status: EquivalenceStatus::Equivalent,
            checked_assignments: 0,
        }),
        Ok(Some(bits)) => {
            let input = bits.iter().enumerate().fold(0_u64, |state, (index, bit)| {
                if *bit {
                    state | (1_u64 << index)
                } else {
                    state
                }
            });
            Ok(EquivalenceResult {
                status: EquivalenceStatus::NotEquivalent {
                    input,
                    left_output: evaluate(left, input),
                    right_output: evaluate(right, input),
                },
                checked_assignments: 0,
            })
        }
        Err(error) => Ok(EquivalenceResult::inconclusive(format!(
            "SAT solver failed: {error}"
        ))),
    }
}

/// Errors that prevent a comparison from being started.
#[derive(Debug, Error)]
pub enum CheckError {
    #[error("invalid QCI circuit: {0}")]
    InvalidCircuit(#[from] quosep_qci::ValidationError),
    #[error("circuit widths differ: left has {left}, right has {right} qubits")]
    QubitCountMismatch { left: u32, right: u32 },
}

/// Compare two QCI circuits as reversible computational-basis permutations.
///
/// Supported operations are barriers, identity, X, controlled-X (including
/// negative and multiple controls), SWAP, and controlled-SWAP. All other
/// operations produce an explicit `Inconclusive` result.
///
/// This first implementation enumerates every input assignment and is
/// therefore bounded by `config.max_assignments`. It is an exact checker
/// within that bound, not a SAT-based CEC engine.
pub fn check_equivalence(
    left: &Circuit,
    right: &Circuit,
    config: CheckConfig,
) -> Result<EquivalenceResult, CheckError> {
    left.validate()?;
    right.validate()?;

    if left.num_qubits != right.num_qubits {
        return Err(CheckError::QubitCountMismatch {
            left: left.num_qubits,
            right: right.num_qubits,
        });
    }

    if let Some(reason) = unsupported_reason(left).or_else(|| unsupported_reason(right)) {
        return Ok(EquivalenceResult::inconclusive(reason));
    }

    let qubits = left.num_qubits;
    if qubits >= u64::BITS {
        return Ok(EquivalenceResult::inconclusive(format!(
            "{qubits} qubits exceed the u64 state representation limit"
        )));
    }

    let assignments = 1_u64 << qubits;
    if assignments > config.max_assignments {
        return Ok(EquivalenceResult::inconclusive(format!(
            "{assignments} input assignments exceed the configured limit of {}",
            config.max_assignments
        )));
    }

    for input in 0..assignments {
        let left_output = evaluate(left, input);
        let right_output = evaluate(right, input);
        if left_output != right_output {
            return Ok(EquivalenceResult {
                status: EquivalenceStatus::NotEquivalent {
                    input,
                    left_output,
                    right_output,
                },
                checked_assignments: input + 1,
            });
        }
    }

    Ok(EquivalenceResult {
        status: EquivalenceStatus::Equivalent,
        checked_assignments: assignments,
    })
}

fn unsupported_reason(circuit: &Circuit) -> Option<String> {
    for (index, operation) in circuit.operations.iter().enumerate() {
        match operation {
            Operation::Barrier { .. } => {}
            Operation::Gate(gate) => {
                if !gate.params.is_empty() || !gate.parameter_values.is_empty() {
                    return Some(format!(
                        "operation {index}: parameterized gates are not supported"
                    ));
                }
                match gate.gate {
                    Gate::I | Gate::X | Gate::Swap => {}
                    gate => {
                        return Some(format!(
                            "operation {index}: gate {gate:?} is outside the reversible-permutation subset"
                        ));
                    }
                }
            }
            Operation::Measure { .. } => {
                return Some(format!("operation {index}: measurement is not supported"));
            }
            Operation::Reset { .. } => {
                return Some(format!("operation {index}: reset is not supported"));
            }
            Operation::IfElse { .. } => {
                return Some(format!(
                    "operation {index}: dynamic classical control is not supported"
                ));
            }
        }
    }
    if !circuit.blocks.is_empty() {
        return Some("operation blocks are not supported".into());
    }
    None
}

fn evaluate(circuit: &Circuit, input: u64) -> u64 {
    let mut state = input;
    for operation in &circuit.operations {
        match operation {
            Operation::Barrier { .. } => {}
            Operation::Gate(gate) => {
                let enabled = gate
                    .controls
                    .iter()
                    .all(|control| ((state >> control.qubit) & 1) == u64::from(control.value));
                if !enabled {
                    continue;
                }

                match gate.gate {
                    Gate::I => {}
                    Gate::X => state ^= 1_u64 << gate.targets[0],
                    Gate::Swap => {
                        let left = 1_u64 << gate.targets[0];
                        let right = 1_u64 << gate.targets[1];
                        if (state & left == 0) != (state & right == 0) {
                            state ^= left | right;
                        }
                    }
                    _ => unreachable!("unsupported gates are rejected before evaluation"),
                }
            }
            _ => unreachable!("unsupported operations are rejected before evaluation"),
        }
    }
    state
}

#[cfg(test)]
mod tests {
    use super::*;
    use quosep_qci::{ClassicalExpression, Control, GateOperation};

    fn circuit(qubits: u32, operations: Vec<Operation>) -> Circuit {
        let mut circuit = Circuit::new(qubits);
        circuit.operations = operations;
        circuit
    }

    fn x(target: u32) -> Operation {
        Operation::Gate(GateOperation::new(Gate::X, vec![target]))
    }

    fn controlled_x(control: u32, value: bool, target: u32) -> Operation {
        let mut gate = GateOperation::new(Gate::X, vec![target]);
        gate.controls.push(Control {
            qubit: control,
            value,
        });
        Operation::Gate(gate)
    }

    #[test]
    fn identical_reversible_circuits_are_equivalent() {
        let left = circuit(3, vec![x(0), controlled_x(0, true, 2)]);
        let right = circuit(3, vec![x(0), controlled_x(0, true, 2)]);
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert_eq!(result.status, EquivalenceStatus::Equivalent);
        assert_eq!(result.checked_assignments, 8);
    }

    #[test]
    fn cancelling_controlled_x_matches_empty_circuit() {
        let left = circuit(
            3,
            vec![
                controlled_x(0, true, 2),
                controlled_x(1, false, 2),
                controlled_x(0, true, 2),
                controlled_x(1, false, 2),
            ],
        );
        let right = circuit(3, vec![]);
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert_eq!(result.status, EquivalenceStatus::Equivalent);
    }

    #[test]
    fn swap_matches_three_controlled_x_operations() {
        let left = circuit(
            2,
            vec![
                controlled_x(0, true, 1),
                controlled_x(1, true, 0),
                controlled_x(0, true, 1),
            ],
        );
        let right = circuit(
            2,
            vec![Operation::Gate(GateOperation::new(Gate::Swap, vec![0, 1]))],
        );
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert_eq!(result.status, EquivalenceStatus::Equivalent);
    }

    #[test]
    fn non_equivalent_circuits_return_a_counterexample() {
        let left = circuit(1, vec![x(0)]);
        let right = circuit(1, vec![]);
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert_eq!(
            result.status,
            EquivalenceStatus::NotEquivalent {
                input: 0,
                left_output: 1,
                right_output: 0,
            }
        );
        assert_eq!(result.checked_assignments, 1);
    }

    #[test]
    fn negative_control_is_respected() {
        let left = circuit(2, vec![controlled_x(0, false, 1)]);
        let right = circuit(2, vec![x(0), controlled_x(0, true, 1), x(0)]);
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert_eq!(result.status, EquivalenceStatus::Equivalent);
    }

    #[test]
    fn unsupported_quantum_gates_are_inconclusive() {
        let left = circuit(
            1,
            vec![Operation::Gate(GateOperation::new(Gate::H, vec![0]))],
        );
        let right = circuit(1, vec![]);
        let result = check_equivalence(&left, &right, CheckConfig::default()).unwrap();
        assert!(matches!(
            result.status,
            EquivalenceStatus::Inconclusive { .. }
        ));
    }

    #[test]
    fn measurement_and_dynamic_control_are_not_silently_ignored() {
        let mut measured = circuit(
            1,
            vec![Operation::Measure {
                qubit: 0,
                target: 0,
                op_id: None,
            }],
        );
        measured.num_clbits = 1;
        let empty = circuit(1, vec![]);
        assert!(matches!(
            check_equivalence(&measured, &empty, CheckConfig::default())
                .unwrap()
                .status,
            EquivalenceStatus::Inconclusive { .. }
        ));

        let mut dynamic = circuit(1, vec![]);
        dynamic
            .required_features
            .push("dynamic.classical_if".into());
        let block = dynamic.add_block(vec![x(0)]);
        dynamic.operations.push(Operation::IfElse {
            condition: ClassicalExpression::literal(true),
            then_block: block,
            else_block: None,
            op_id: None,
        });
        assert!(matches!(
            check_equivalence(&dynamic, &empty, CheckConfig::default())
                .unwrap()
                .status,
            EquivalenceStatus::Inconclusive { .. }
        ));
    }

    #[test]
    fn assignment_limit_is_reported_as_inconclusive() {
        let left = circuit(4, vec![]);
        let right = circuit(4, vec![]);
        let result = check_equivalence(&left, &right, CheckConfig { max_assignments: 8 }).unwrap();
        assert!(matches!(
            result.status,
            EquivalenceStatus::Inconclusive { .. }
        ));
        assert_eq!(result.checked_assignments, 0);
    }

    #[test]
    fn mismatched_widths_are_rejected() {
        let left = circuit(1, vec![]);
        let right = circuit(2, vec![]);
        assert!(matches!(
            check_equivalence(&left, &right, CheckConfig::default()),
            Err(CheckError::QubitCountMismatch { .. })
        ));
    }

    #[test]
    fn sat_backend_proves_swap_decomposition() {
        let left = circuit(
            2,
            vec![
                controlled_x(0, true, 1),
                controlled_x(1, true, 0),
                controlled_x(0, true, 1),
            ],
        );
        let right = circuit(
            2,
            vec![Operation::Gate(GateOperation::new(Gate::Swap, vec![0, 1]))],
        );
        let result = check_equivalence_sat(&left, &right).unwrap();
        assert_eq!(result.status, EquivalenceStatus::Equivalent);
    }

    #[test]
    fn sat_backend_returns_a_valid_counterexample() {
        let left = circuit(1, vec![x(0)]);
        let right = circuit(1, vec![]);
        let result = check_equivalence_sat(&left, &right).unwrap();
        let EquivalenceStatus::NotEquivalent {
            input,
            left_output,
            right_output,
        } = result.status
        else {
            panic!("expected a SAT counterexample");
        };
        assert_ne!(evaluate(&left, input), evaluate(&right, input));
        assert_eq!(left_output, evaluate(&left, input));
        assert_eq!(right_output, evaluate(&right, input));
    }

    #[test]
    fn sat_backend_respects_negative_controls() {
        let left = circuit(2, vec![controlled_x(0, false, 1)]);
        let right = circuit(2, vec![x(0), controlled_x(0, true, 1), x(0)]);
        assert_eq!(
            check_equivalence_sat(&left, &right).unwrap().status,
            EquivalenceStatus::Equivalent
        );
    }

    #[test]
    fn sat_backend_matches_exhaustive_backend_across_small_circuit_pairs() {
        let circuits = vec![
            circuit(3, vec![]),
            circuit(3, vec![x(0)]),
            circuit(3, vec![x(1)]),
            circuit(3, vec![controlled_x(0, true, 2)]),
            circuit(3, vec![controlled_x(0, false, 2)]),
            circuit(3, vec![controlled_x(1, true, 0), controlled_x(0, true, 1)]),
            circuit(
                3,
                vec![Operation::Gate(GateOperation::new(Gate::Swap, vec![0, 2]))],
            ),
            circuit(
                3,
                vec![
                    controlled_x(0, true, 1),
                    controlled_x(1, true, 2),
                    controlled_x(0, true, 1),
                ],
            ),
            circuit(
                3,
                vec![
                    Operation::Gate(GateOperation::new(Gate::Swap, vec![0, 1])),
                    controlled_x(2, false, 0),
                    Operation::Gate(GateOperation::new(Gate::Swap, vec![1, 2])),
                ],
            ),
        ];

        for (left_index, left) in circuits.iter().enumerate() {
            for (right_index, right) in circuits.iter().enumerate() {
                let exhaustive = check_equivalence(left, right, CheckConfig::default()).unwrap();
                let sat = check_equivalence_sat(left, right).unwrap();

                match (&exhaustive.status, &sat.status) {
                    (EquivalenceStatus::Equivalent, EquivalenceStatus::Equivalent) => {}
                    (
                        EquivalenceStatus::NotEquivalent { .. },
                        EquivalenceStatus::NotEquivalent {
                            input,
                            left_output,
                            right_output,
                        },
                    ) => {
                        assert_ne!(
                            left_output, right_output,
                            "SAT counterexample outputs must differ for pair ({left_index}, {right_index})"
                        );
                        assert_eq!(*left_output, evaluate(left, *input));
                        assert_eq!(*right_output, evaluate(right, *input));
                    }
                    (expected, actual) => panic!(
                        "backend disagreement for pair ({left_index}, {right_index}): exhaustive={expected:?}, SAT={actual:?}"
                    ),
                }
            }
        }
    }

    #[test]
    fn sat_backend_matches_exhaustive_for_generated_circuit_sequences() {
        let mut circuits = Vec::new();
        for seed in 0_u32..16 {
            let mut operations = Vec::new();
            for position in 0_u32..5 {
                match (seed.wrapping_mul(7) + position.wrapping_mul(5) + seed / 3) % 6 {
                    0 => operations.push(x(0)),
                    1 => operations.push(x(2)),
                    2 => operations.push(controlled_x(0, true, 1)),
                    3 => operations.push(controlled_x(1, true, 2)),
                    4 => operations.push(controlled_x(2, false, 0)),
                    _ => operations.push(Operation::Gate(GateOperation::new(
                        Gate::Swap,
                        vec![0, 2],
                    ))),
                }
            }
            circuits.push(circuit(3, operations));
        }

        for (left_index, left) in circuits.iter().enumerate() {
            for (right_index, right) in circuits.iter().enumerate() {
                let exhaustive = check_equivalence(left, right, CheckConfig::default()).unwrap();
                let sat = check_equivalence_sat(left, right).unwrap();
                match (&exhaustive.status, &sat.status) {
                    (EquivalenceStatus::Equivalent, EquivalenceStatus::Equivalent) => {}
                    (
                        EquivalenceStatus::NotEquivalent { .. },
                        EquivalenceStatus::NotEquivalent {
                            input,
                            left_output,
                            right_output,
                        },
                    ) => {
                        assert_ne!(left_output, right_output);
                        assert_eq!(*left_output, evaluate(left, *input));
                        assert_eq!(*right_output, evaluate(right, *input));
                    }
                    (expected, actual) => panic!(
                        "backend disagreement for generated pair ({left_index}, {right_index}): exhaustive={expected:?}, SAT={actual:?}"
                    ),
                }
            }
        }
    }

    #[test]
    fn barriers_do_not_change_basis_permutation() {
        let left = circuit(
            2,
            vec![
                Operation::Barrier {
                    qubits: vec![0, 1],
                    op_id: None,
                },
                x(0),
            ],
        );
        let right = circuit(2, vec![x(0)]);
        assert_eq!(
            check_equivalence(&left, &right, CheckConfig::default())
                .unwrap()
                .status,
            EquivalenceStatus::Equivalent
        );
    }
}
