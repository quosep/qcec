# qcec

Independent equivalence checking for Quosep circuits.

## Current scope

The initial backend performs bounded exhaustive evaluation of computational-basis inputs. It checks the reversible-permutation subset of QCI 0.4.0:

- `I`
- `X`, including positive, negative, and multiple controls
- `SWAP`, including controlled-SWAP
- `Barrier` (ignored as a semantic no-op)

Parameterized gates, phase gates, general quantum gates, measurement, reset, and dynamic classical control are reported as **inconclusive**. They are never silently dropped.

This implementation is an exact exhaustive checker within its configured input-assignment limit. It is **not yet a SAT-based CEC implementation**. The public result model is intended to support a future SAT backend.

## Example

```rust
use quosep_qcec::{check_equivalence, CheckConfig, EquivalenceStatus};
use quosep_qci::{Circuit, Gate, GateOperation, Operation};

let mut before = Circuit::new(1);
before.operations.push(Operation::Gate(GateOperation::new(Gate::X, vec![0])));
before.operations.push(Operation::Gate(GateOperation::new(Gate::X, vec![0])));

let after = Circuit::new(1);
let result = check_equivalence(&before, &after, CheckConfig::default())?;
assert_eq!(result.status, EquivalenceStatus::Equivalent);
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Result semantics

- `Equivalent`: every input assignment was checked and outputs matched.
- `NotEquivalent`: a concrete counterexample input and both outputs are returned.
- `Inconclusive`: the operation subset or configured exhaustive limit prevented a decision.
- `CheckError`: malformed QCI input or incompatible circuit widths prevented a check.

A result is only `Equivalent` after the complete input space has been enumerated.

## Development

```sh
cargo fmt --all -- --check
cargo test --all-targets
cargo clippy --all-targets -- -D warnings
```

The QCI dependency is pinned to an exact Git revision for reproducible builds. QCI's component SemVer remains the compatibility authority; the Git revision records source provenance.
