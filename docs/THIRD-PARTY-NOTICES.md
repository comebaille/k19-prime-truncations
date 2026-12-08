# Third-party notices

`PerronTriangleModern.lean` adapts arguments and source from [OpenAI's `math` repository at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/TwoPoint/Fourier), in particular `ModFiveContourKernel.lean`, `ModFivePerronInversion.lean`, `ModFivePerronSeries.lean`, and `ModFiveSmoothedPsi.lean`. See [the upstream Apache 2.0 license](UPSTREAM-APACHE-2.0). Changes include treatment of integer cutoffs, extension to arbitrary moduli, bounds for unnormalized weights, and adjustment to the pinned Lean and Mathlib interfaces.

The nonvanishing proof is not vendored here. The scripts obtain [`quasi-rh` at the pinned revision](https://github.com/AlexKontorovich/quasi-rh/tree/37b0c53d8851dc82c964116c4ea87885274ac7c0). See that repository for authorship, dependencies, and license terms.
