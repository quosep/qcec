//! CNF encoding for equivalence miters over the reversible-permutation subset.

use quosep_qci::{Circuit, Gate, Operation};
use thiserror::Error;
use varisat::{lit::Lit, solver::Solver};

/// A DIMACS-style CNF formula. Literals are signed, one-based variable IDs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CnfFormula {
    pub variable_count: u32,
    pub clauses: Vec<Vec<i32>>,
}

/// A miter whose satisfying assignments are precisely inputs on which the
/// two encoded circuits produce different computational-basis outputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CnfMiter {
    pub formula: CnfFormula,
    /// Shared input variables, ordered by qubit index (qubit 0 is the LSB).
    pub input_variables: Vec<i32>,
    pub left_output_variables: Vec<i32>,
    pub right_output_variables: Vec<i32>,
}

#[derive(Debug, Error)]
pub enum CnfError {
    #[error("invalid QCI circuit: {0}")]
    InvalidCircuit(#[from] quosep_qci::ValidationError),
    #[error("circuit widths differ: left has {left}, right has {right} qubits")]
    QubitCountMismatch { left: u32, right: u32 },
    #[error("operation {operation}: {reason}")]
    UnsupportedOperation { operation: usize, reason: String },
    #[error("operation blocks are not supported by the CNF encoder")]
    OperationBlocks,
    #[error("circuit width exceeds the supported variable-index range")]
    TooManyVariables,
}

/// Solve a previously encoded miter.
///
/// Returns the input assignment when the miter is satisfiable (the circuits
/// differ), or `None` when it is unsatisfiable (the circuits are equivalent
/// within this encoder's supported semantics).
pub fn solve_equivalence_miter(miter: &CnfMiter) -> Result<Option<Vec<bool>>, String> {
    let mut dimacs = format!(
        "p cnf {} {}\n",
        miter.formula.variable_count,
        miter.formula.clauses.len()
    );
    for clause in &miter.formula.clauses {
        for literal in clause {
            dimacs.push_str(&format!("{literal} "));
        }
        dimacs.push_str("0\n");
    }

    let mut solver = Solver::new();
    solver
        .add_dimacs_cnf(dimacs.as_bytes())
        .map_err(|error| error.to_string())?;
    let satisfiable = solver.solve().map_err(|error| error.to_string())?;
    if !satisfiable {
        return Ok(None);
    }

    let model = solver
        .model()
        .ok_or_else(|| "SAT solver returned SAT without a model".to_string())?;
    let input = miter
        .input_variables
        .iter()
        .map(|variable| model.contains(&Lit::from_dimacs(*variable as isize)))
        .collect();
    Ok(Some(input))
}

/// Encode two circuits with shared inputs and an output-difference miter.
///
/// The formula is satisfiable iff a counterexample input exists. This function
/// only builds the formula; it does not invoke a SAT solver.
pub fn encode_equivalence_miter(left: &Circuit, right: &Circuit) -> Result<CnfMiter, CnfError> {
    left.validate()?;
    right.validate()?;
    if left.num_qubits != right.num_qubits {
        return Err(CnfError::QubitCountMismatch {
            left: left.num_qubits,
            right: right.num_qubits,
        });
    }

    validate_supported(left)?;
    validate_supported(right)?;

    // Every input and output bit needs a variable, plus a bounded number of
    // intermediate variables for each supported gate.
    let input_and_difference_variables = u64::from(left.num_qubits)
        .checked_mul(2)
        .ok_or(CnfError::TooManyVariables)?;
    let gate_variables = left
        .operations
        .iter()
        .chain(&right.operations)
        .try_fold(0_u64, |total, operation| {
            let Operation::Gate(gate) = operation else {
                return Some(total);
            };
            let additional = match gate.gate {
                Gate::I => 0,
                Gate::X => 2,
                Gate::Swap => 3,
                _ => 0,
            };
            total.checked_add(additional)
        })
        .ok_or(CnfError::TooManyVariables)?;
    if input_and_difference_variables
        .checked_add(gate_variables)
        .is_none_or(|count| count > i32::MAX as u64)
    {
        return Err(CnfError::TooManyVariables);
    }

    let mut builder = Builder::default();
    let input_variables = (0..left.num_qubits)
        .map(|_| builder.new_var())
        .collect::<Vec<_>>();
    let left_output_variables = encode_circuit(&mut builder, left, &input_variables)?;
    let right_output_variables = encode_circuit(&mut builder, right, &input_variables)?;

    let differences = left_output_variables
        .iter()
        .zip(&right_output_variables)
        .map(|(&a, &b)| {
            let diff = builder.new_var();
            builder.encode_xor(a, b, diff);
            diff
        })
        .collect::<Vec<_>>();

    // At least one output bit must differ.
    builder.clauses.push(differences);
    Ok(CnfMiter {
        formula: CnfFormula {
            variable_count: builder.next_variable as u32,
            clauses: builder.clauses,
        },
        input_variables,
        left_output_variables,
        right_output_variables,
    })
}

fn validate_supported(circuit: &Circuit) -> Result<(), CnfError> {
    if !circuit.blocks.is_empty() {
        return Err(CnfError::OperationBlocks);
    }
    for (operation, item) in circuit.operations.iter().enumerate() {
        match item {
            Operation::Barrier { .. } => {}
            Operation::Gate(gate) => {
                if !gate.params.is_empty() || !gate.parameter_values.is_empty() {
                    return Err(CnfError::UnsupportedOperation {
                        operation,
                        reason: "parameterized gates are unsupported".into(),
                    });
                }
                if !matches!(gate.gate, Gate::I | Gate::X | Gate::Swap) {
                    return Err(CnfError::UnsupportedOperation {
                        operation,
                        reason: format!(
                            "gate {:?} is not a reversible permutation gate",
                            gate.gate
                        ),
                    });
                }
            }
            _ => {
                return Err(CnfError::UnsupportedOperation {
                    operation,
                    reason: "measurement, reset, and dynamic control are unsupported".into(),
                });
            }
        }
    }
    Ok(())
}

fn encode_circuit(
    builder: &mut Builder,
    circuit: &Circuit,
    inputs: &[i32],
) -> Result<Vec<i32>, CnfError> {
    let mut state = inputs.to_vec();
    for (index, operation) in circuit.operations.iter().enumerate() {
        let Operation::Gate(gate) = operation else {
            continue;
        };
        if gate.gate == Gate::I {
            continue;
        }

        let enable = builder.new_var();
        let controls = gate
            .controls
            .iter()
            .map(|control| {
                let variable = state[control.qubit as usize];
                if control.value {
                    variable
                } else {
                    -variable
                }
            })
            .collect::<Vec<_>>();
        builder.encode_and(&controls, enable);

        match gate.gate {
            Gate::X => {
                let target = gate.targets[0] as usize;
                let output = builder.new_var();
                builder.encode_xor(state[target], enable, output);
                state[target] = output;
            }
            Gate::Swap => {
                let a = gate.targets[0] as usize;
                let b = gate.targets[1] as usize;
                let old_a = state[a];
                let old_b = state[b];
                let new_a = builder.new_var();
                let new_b = builder.new_var();
                builder.encode_mux(enable, old_b, old_a, new_a);
                builder.encode_mux(enable, old_a, old_b, new_b);
                state[a] = new_a;
                state[b] = new_b;
            }
            Gate::I => unreachable!(),
            other => {
                return Err(CnfError::UnsupportedOperation {
                    operation: index,
                    reason: format!("gate {other:?} is unsupported"),
                });
            }
        }
    }
    Ok(state)
}

#[derive(Default)]
struct Builder {
    next_variable: i32,
    clauses: Vec<Vec<i32>>,
}

impl Builder {
    fn new_var(&mut self) -> i32 {
        self.next_variable += 1;
        self.next_variable
    }

    /// Encode output <=> AND(literals). An empty conjunction is true.
    fn encode_and(&mut self, literals: &[i32], output: i32) {
        for &literal in literals {
            self.clauses.push(vec![-output, literal]);
        }
        let mut reverse = Vec::with_capacity(literals.len() + 1);
        reverse.push(output);
        reverse.extend(literals.iter().map(|literal| -*literal));
        self.clauses.push(reverse);
    }

    /// Encode output = left XOR right.
    fn encode_xor(&mut self, left: i32, right: i32, output: i32) {
        self.clauses.push(vec![left, right, -output]);
        self.clauses.push(vec![left, -right, output]);
        self.clauses.push(vec![-left, right, output]);
        self.clauses.push(vec![-left, -right, -output]);
    }

    /// Encode output = selector ? when_true : when_false.
    fn encode_mux(&mut self, selector: i32, when_true: i32, when_false: i32, output: i32) {
        self.clauses.push(vec![-selector, -when_true, output]);
        self.clauses.push(vec![-selector, when_true, -output]);
        self.clauses.push(vec![selector, -when_false, output]);
        self.clauses.push(vec![selector, when_false, -output]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use quosep_qci::GateOperation;

    fn circuit(qubits: u32, operations: Vec<Operation>) -> Circuit {
        let mut circuit = Circuit::new(qubits);
        circuit.operations = operations;
        circuit
    }

    fn x(target: u32) -> Operation {
        Operation::Gate(GateOperation::new(Gate::X, vec![target]))
    }

    fn cx(control: u32, target: u32) -> Operation {
        let mut gate = GateOperation::new(Gate::X, vec![target]);
        gate.controls.push(quosep_qci::Control {
            qubit: control,
            value: true,
        });
        Operation::Gate(gate)
    }

    #[test]
    fn identical_circuits_have_no_output_difference_constraint_witness() {
        let circuit = circuit(2, vec![x(0), cx(0, 1)]);
        let miter = encode_equivalence_miter(&circuit, &circuit).unwrap();
        assert_eq!(miter.input_variables.len(), 2);
        assert_eq!(miter.left_output_variables.len(), 2);
        assert!(!miter.formula.clauses.last().unwrap().is_empty());
    }

    #[test]
    fn different_circuits_encode_an_output_difference() {
        let left = circuit(1, vec![x(0)]);
        let right = circuit(1, vec![]);
        let miter = encode_equivalence_miter(&left, &right).unwrap();
        assert_ne!(miter.left_output_variables, miter.right_output_variables);
        assert_eq!(miter.formula.clauses.last().unwrap().len(), 1);
    }

    #[test]
    fn sat_solver_proves_identical_circuits_equivalent() {
        let circuit = circuit(2, vec![x(0), cx(0, 1)]);
        let miter = encode_equivalence_miter(&circuit, &circuit).unwrap();
        assert_eq!(solve_equivalence_miter(&miter).unwrap(), None);
    }

    #[test]
    fn sat_solver_finds_a_counterexample() {
        let left = circuit(1, vec![x(0)]);
        let right = circuit(1, vec![]);
        let miter = encode_equivalence_miter(&left, &right).unwrap();
        assert!(solve_equivalence_miter(&miter).unwrap().is_some());
    }

    #[test]
    fn phase_gates_are_rejected() {
        let left = circuit(
            1,
            vec![Operation::Gate(GateOperation::new(Gate::Z, vec![0]))],
        );
        let right = circuit(1, vec![]);
        assert!(matches!(
            encode_equivalence_miter(&left, &right),
            Err(CnfError::UnsupportedOperation { .. })
        ));
    }

    #[test]
    fn negative_controls_are_encoded_as_negated_literals() {
        let mut gate = GateOperation::new(Gate::X, vec![1]);
        gate.controls.push(quosep_qci::Control {
            qubit: 0,
            value: false,
        });
        let left = circuit(2, vec![Operation::Gate(gate)]);
        let right = circuit(2, vec![]);
        let miter = encode_equivalence_miter(&left, &right).unwrap();
        assert!(miter
            .formula
            .clauses
            .iter()
            .any(|clause| clause.contains(&-miter.input_variables[0])));
    }
}
