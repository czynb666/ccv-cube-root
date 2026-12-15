# CCV: Lean verification

The Lake root `CCV.lean` imports `CCV/Paper.lean`. That entry point imports
the core results and the applications and prints the axioms of the main
declarations. The source bundle contains just this import closure, this
guide and the Lake project files. Lean 4.36.0 supplies all external imports.

From this directory, with that toolchain installed:

```sh
lake build
lake env lean CCV/Paper.lean
```

The second command displays the top-level axiom checks even after a cached
build. A clean build compiles over a thousand modules. No network data,
precomputed circuit, external solver, Mathlib or prebuilt CCV object file
is required. The size of a Lean build is not the workspace of the modeled
algorithm.

## Reading the statements

| Claim | Declaration | First definition to unfold |
| --- | --- | --- |
| Boolean records | `CCV.BooleanUniform.comparisons` | `CCV.BooleanUniform.Bound` |
| Ordered pairs of named wires | `CCV.NamedCursor.Packet.named` | `CCV.NamedCursor.Packet.Bound` |
| Mixed networks | `CCV.MixedUniform.mixed` | `CCV.MixedUniform.Bound` |
| One mixed port as a single symbol | `CCV.ValueScan.whole_value` | `CCV.ValueScan.program` |
| Strict ranking tables | `CCV.DraftCursor.strict_rankings` | `CCV.DraftCursor.Bound` |
| Verifiable descriptions | `CCV.HistoryVerifier.verifiable_descriptions` | `CCV.HistoryVerifier.Instance.Measured` |
| Fixed readout obstruction | `CCV.Pressure.fixed_network` | `CCV.Pressure.run` |

`CCV.Networks` connects the three encodings to consuming sequential
executions. `CCV.Headers` certifies that the circuit sizes themselves can
be computed by fixed finite controls. `Capacity.blocks s` is the least
positive integer whose cube exceeds `s`. `Replay.sizeBits L` is the binary
length of `L+2`. The exponents and finite controls in the resource bounds
do not vary with the input dimensions. The external table in the mixed
case has a fixed polynomial cap, and the atom count is at least three.

The finite-control gate generator has two bit stacks. The read-only
parameters encode public dimensions, not data. The evaluator replays a
path from its root to recover an address instead of putting a full address
in every frame. `Generator.Boot.workspace` uses separate historical maxima
for the five stacks. The complete-symbol scan and the conditional history
verifier use bounded registers plus submachine transitions with a per-track
workspace measure. They make no claim about polynomial evaluation time.

The aim is the bounds and their semantics, not a line-for-line translation
of the analytic proof. The mixed construction uses finite rational estimates,
integer rescaling and direct precision doubling of an ordered quadratic
system. The history result requires a static supplier and a successful
witness. The scale obstruction concerns the specified encodings only.
