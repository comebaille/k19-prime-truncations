# Conjecture 1.9 on left prime truncations

This repository contains a manuscript and Lean formalization of Conjecture 1.9 in Vivian Kuperberg and Matilde Lalín, [*Distributions of left prime truncations*](https://arxiv.org/abs/2603.08451v1), for each fixed integer base.

- [Manuscript (PDF, in French)](manuscript/k19-manuscrit.pdf) · [LaTeX source](manuscript/k19-manuscrit.tex)
- [Final Lean theorem](Proofs/K19PublicZeroFreeCandidate.lean): `NexusFormalisation.Jalon6.published_conjecture19_from_external_zero_free`
- [Third-party notices](docs/THIRD-PARTY-NOTICES.md)

The paper proof uses the published estimate of Thorner and Zaman. The formalized route separately imports a uniform nonvanishing theorem from [`quasi-rh` at commit `37b0c53d8851`](https://github.com/AlexKontorovich/quasi-rh/tree/37b0c53d8851dc82c964116c4ea87885274ac7c0). The final statement has no unproved analytic premise. Its only axiomatic dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Install Git, Bash, Python 3, and Lean 4.34.1 with `lake` and `leanchecker` (see `lean-toolchain`). Allow several gigabytes for the external dependencies. Then run:

```sh
bash scripts/bootstrap-public.sh
bash scripts/replay.sh
```

The first command obtains and builds the pinned public dependency. The second verifies pins and source digests, builds 52 project modules from source, checks 192 distinct axiom reports, and runs an ordinary kernel replay of the external and final declarations. The project replay refuses to reuse private build objects. A previously built, matching public dependency can be selected with `K19_PUBLIC_ROOT=/path/to/quasi-rh`.

## AI disclosure

Generative AI tools contributed to developing the proof, drafting the manuscript, and producing the Lean formalization. Lean's kernel checked the final formalization. The manuscript has not undergone external peer review.
