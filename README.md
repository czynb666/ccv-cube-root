# Cube-Root Depth and Space for Comparator Circuit Value

Tianbao Zhou, Lutong Zou, Kairui Yang, Zihan Wang, Xu Miao, and Tong Yang.
The first three authors share equal authorship. Tong Yang is the corresponding author.

[Preprint (PDF)](ccv-cube-root.pdf) | [Lean proofs](ccv-lean/CCV/Paper.lean) | [Theorem guide](ccv-lean/README.md) | [Download the Lean project](https://github.com/czynb666/ccv-cube-root/releases/download/lean-v0.1.0/ccv-lean.tar.gz)

For Boolean comparator circuits, the paper gives logspace-uniform, polynomial-size
circuits of cube-root depth up to logarithmic factors. A designated output can
be computed deterministically within the same asymptotic number of work bits.
The paper also treats mixed networks over height-two lattices.

## Check the proofs

With Lean 4.36.0 installed, run these commands from the repository root or
from the directory containing the extracted `ccv-lean/` folder:

```sh
cd ccv-lean
lake build
lake env lean CCV/Paper.lean
```

The project depends only on `Init` and `Std`. The last command prints the
axiom dependencies of 30 declarations. In a clean build, their combined
dependencies were `propext`, `Classical.choice`, and `Quot.sound`.

Start with [`CCV.BooleanUniform.comparisons`](ccv-lean/CCV/BooleanUniform.lean)
and [`CCV.MixedUniform.mixed`](ccv-lean/CCV/MixedUniform.lean). The formalization
proves both main bounds. Some intermediate arguments differ from the paper,
notably the finite rational estimates and the truncated series solver.

The release asset `ccv-lean.tar.gz` contains the same files as `ccv-lean/`.
Its SHA-256 is `2128a50765ea9a6262ad220498a8dff773bcc1d788b21b1534b6f86cd4baf37a`.
GitHub's automatic source archives include the entire repository and have
different hashes.

## Disclosure

The mathematical arguments and manuscript were generated using OpenAI GPT
(Codex). A human has checked and understood parts of the work. A full human
mathematical review is pending. The [preprint](ccv-cube-root.pdf) is licensed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
