# qcec

Independent equivalence checking for Quosep circuits.

## Current scope

The library currently provides two backends over the reversible-permutation subset of QCI 0.4.0:\n\n- `check_equivalence`: bounded exhaustive evaluation of computational-basis inputs.\n- `check_equivalence_sat`: CNF output-difference miter solved with Varisat. SAT returns a counterexample; UNSAT proves equivalence within the supported gate semantics.\n\nBoth backends support:

- `I`
- `X`, including positive, negative, and multiple controls
- `SWAP`, including controlled-SWAP
- `Barrier` (ignored as a semantic no-op)

Parameterized gates, phase gates, general quantum gates, measurement, reset, and dynamic classical control are reported as **inconclusive**. They are never silently dropped.

The SAT encoder is independent of QOpt and models controlled-X and controlled-SWAP using Boolean constraints. It checks equality of all output bits for the same input; it does not model phases or general quantum amplitudes. The exhaustive backend remains useful as a small-instance reference implementation. SAT counterexample reporting currently uses the public `u64` result representation and is limited to 63 qubits.

## Example

```rust
use quosep_qcec::{check_equivalence_sat, EquivalenceStatus};
use quosep_qci::{Circuit, Gate, GateOperation, Operation};

let mut before = Circuit::new(1);
before.operations.push(Operation::Gate(GateOperation::new(Gate::X, vec![0])));
before.operations.push(Operation::Gate(GateOperation::new(Gate::X, vec![0])));

let after = Circuit::new(1);
let result = check_equivalence_sat(&before, &after)?;
assert_eq!(result.status, EquivalenceStatus::Equivalent);
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Result semantics

- `Equivalent`: the selected backend established that all possible inputs produce matching outputs (exhaustive enumeration or SAT/UNSAT proof).
- `NotEquivalent`: a concrete counterexample input and both outputs are returned.
- `Inconclusive`: the operation subset, solver, or configured exhaustive limit prevented a decision.
- `CheckError`: malformed QCI input or incompatible circuit widths prevented a check.

The exhaustive backend returns `Equivalent` only after complete enumeration. The SAT backend returns it only after the output-difference miter is proven UNSAT.

## Development

```sh
cargo fmt --all -- --check
cargo test --all-targets
cargo clippy --all-targets -- -D warnings
```

The QCI dependency is pinned to an exact Git revision for reproducible builds. QCI's component SemVer remains the compatibility authority; the Git revision records source provenance.
