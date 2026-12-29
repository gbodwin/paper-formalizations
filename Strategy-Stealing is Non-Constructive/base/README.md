# Strategy-Stealing is Non-Constructive [Lean formalization]

Private standalone verification package for Greg Bodwin and Ofer Grossman's [arXiv v1](https://arxiv.org/pdf/1911.06907v1). The numbered hardness claims are Theorems 1.5 and 1.8. The final declarations Steal.Single.theorem15 and Steal.Single.theorem18 in TapeResults.lean give deterministic, single-tape polynomial-time query generation. See [Single-tape.md](Single-tape.md) for the compiler, exact cost formula, independent checks and machine conventions. The Hex crossing theorem remains proved in the imported modules. Steal.Hex.Parity.crossing, Steal.Hex.emptyBoard and Steal.Hex.exactOpening are unconditional. The two hardness theorems require only Reisch22 and Grier27, respectively. Their earlier modular versions in Results.lean and Stream.lean expose the Hex premise to make the dependency explicit.

This private source archive extends the reviewed 2,363-declaration Hex proof (SHA-256 52ec4722a35a0c020c8546672c28663a5406a6bbde1fc7af87463f817f7fe097). Its 43 proof modules remain byte-identical. Fifteen new modules bring the total to 3,223 declarations. The saved PaperLab HTML and review ZIP remain matched to the earlier Hex checkpoint. This archive has no new web deployment.

* **Correction for review.** [Companion.md](Companion.md) gives a provably smallest six-cell, draw-free counterexample to the claim after Definition 1.3 and a sufficient repair. The two main reductions remain valid. The original version of the Chomp example also requires at least two squares.
* `Steal.Storage.main15` combines the bit-cost hardness reduction and a polynomial-space solver for the promised identical-circuit problem. It takes the full-coloring Hex theorem and Reisch's source hardness result as explicit arguments.
* `Steal.Storage.main18` combines the corresponding results for minimum posets under Grier's source hardness hypothesis.
* `Steal.Storage.upper15` and `upper18` require no external mathematical hypotheses. The explicit stacks are bounded by polynomials in the input bit length. These are typed-input search results. [Statement-map.md](Statement-map.md) gives the machine definitions and [Scope.md](Scope.md) records all corrections and limits.
* The revision also preserves the expanded package (SHA-256 a28049cebd29d3d857890e8f5d445dccab7240f6fa2d3d665dfd77f3140ebca4). It preserves the previous archive, whose SHA-256 is ba8f07a1f6598a21c7b68cab392b414ab82e6bcc36270373d71a703309e6533b. No existing repository setup or public companion was changed.
* Six.sharp proves minimality of the counterexample. Hex.uniqueToken proves the additional uniqueness of r in the Red case. Readback.generalFaithful, smmFaithful and mpFaithful prove that identical query bit strings have identical sets of valid answers.

## Reproduce on Linux

Use the Lean release in lean-toolchain with lean and leanchecker on PATH, and Python 3.11 or newer. There are no third-party Lean or Python dependencies. The check runs offline. From this directory run

```sh
sha256sum -c MANIFEST.sha256
python3 verify.py
```

The verifier builds source copies in a fresh directory, sets LEAN_PATH there, checks every declaration by defining module, replays each module against its imports, tests emitted queries independently, then replays the combined module and its transitive imports into an empty kernel environment. The latter is Lean's own kernel. The combined replay entry is TapeResults.lean. The transition tests use a separate list zipper interpreter. Their transcript in transitions.log was collected separately against the same clean build. The verifier now checks that transcript after kernel replay. The kernel-evaluated witness is in Six.lean. The package includes the recorded transcript. Timings vary with hardware.

The local toolchain was unpacked from the official Lean 4.34.0 Linux x86-64 release. Its compiler commit is 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b. The local tar.zst SHA-256 was caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b.

## Provenance

The pinned source is 1911.06907v1 dated 15 November 2019, 11 PDF pages. The search service returned all 422 numbered text lines from the version-specific PDF. Source-pin.json records the extracted-text digest and ranges, including page and line labels, to distinguish the source from other editions. Direct PDF retrieval returned HTTP 403, so no binary PDF hash is asserted. The article and toolchain are excluded from the archive.

The starting checkout of gbodwin/paper-formalizations was dc376e8efac8c1bc236abbe68d296060d7ba4142. No matching prior formalization appeared there, in the repository default-branch searches for the identifier, title keyword and SMMMove, or in the saved-file and public web searches. These checks cannot exclude an unindexed or privately held development.

To rebuild the byte-identical source archive with its original verification transcript, run `python3 package.py ../rebuilt.zip` with a fresh output path. The fixed ZIP date records the paper version. The manifest pins every archived file except itself. The verifier does not modify the supplied transcript.

