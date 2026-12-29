# Source attribution

The project targets *Optimal Vertex Fault-Tolerant Spanners in Polynomial Time* by Greg Bodwin, Michael Dinitz and Caleb Robelle, [arXiv:2007.08401v3](https://arxiv.org/abs/2007.08401v3). The pinned labelled text used for source line references has 82,878 bytes and SHA-256 `4426679c201653c3c1dcf9995af02fd4f14831b42aa7268e284c31bcba92b873`. This identifies an extracted text record. The PDF is not included.

The graph constructions import the locked mathlib development, commit `5ed2965256430c3649e86755f9576b54eca72435`. The alternative proof for the prescribed-alphabet statement uses these exact source subsets from the earlier verified package.

* Alex Kontorovich and Terence Tao, [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`. Fourteen Lean files, [citation](vendor/PNT/CITATION.cff) and [license](vendor/PNT/LICENSE). The SHA-256 of MediumPNT.lean is `f177fb6df5f6058fdab158dd951922f64a052246892bd319c1b0b9d7feb27d3f`.
* [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect/tree/468e8f58fb4ad6e6ad672a08da6d0d0531e95a97), commit `468e8f58fb4ad6e6ad672a08da6d0d0531e95a97`. Nine Lean files and [license](vendor/Arch/LICENSE). This supports the blueprint annotations in the analytic proof.

The source subsets preserve the imported bytes. The dependency chain for Universal.exact_family uses the proved MediumPNT theorem. This alternative is additional mathematical work, independent of which external references appear in v3. The historical short-prime transfers remain conditional statements. Neither the Baker–Harman–Pintz theorem nor the prime-between-powers hypothesis is assumed for the unconditional result. The vendored additive-combination tactic includes an example inside documentation containing two axiom declarations. No such declarations occur in the verified dependency closure.
