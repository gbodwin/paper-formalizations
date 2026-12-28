# Verification record

## Provenance

The mathematical source is [Very Sparse Additive Spanners and Emulators, arXiv 1505.05630v1](https://arxiv.org/pdf/1505.05630v1), by Greg Bodwin and Virginia Vassilevska Williams, submitted May 21, 2015. This is the ITCS paper. Its first-version identifier and date come from the title-page margin. The later typesetting date does not change the version. Neither the subsequent version nor the related distance-preserver manuscript is a source for this development.

The original inspection used the 12-page PDF reader and rendered page checks. The extraction digest in [web-text.sha256](web-text.sha256) covers the 672 labeled reader lines, joined with LF and no terminal newline. [ranges.tsv](ranges.tsv) gives inclusive spans and hashes under the same convention. The range index preserves the original extraction labels including page-boundary artifacts. It is not a PDF binary checksum. The final supplementary pass used the recorded source clauses and earlier excerpts. It made no new request for the PDF.

The frozen starting point is local commit `f9fc06583108eb7b1cc09e790d35c93eaf379021`. The supplement keeps all 32 defining Lean modules from that revision byte-for-byte. It adds Choice, Printed, Greedy, Demands, Size, Remainder and Consequences and extends the import root and verification clients. The manifest in [frozen.sha256](../receipts/frozen.sha256) covers those 32 unchanged modules. The [source manifest](../receipts/sources.sha256) covers all 40 current Lean library files.

## Reproducible checks

The standalone package has the same Lean version and package locks as [the repository base](https://github.com/gbodwin/paper-formalizations/tree/7bacf7871a0dddd88d72e1ab50a219967e9464f4). The only change in the Lake manifest is the root package name. Lean 4.34.0 is release commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b. The mathlib revision is 5ed2965256430c3649e86755f9576b54eca72435.

- [check.log](../receipts/check.log) records the strict build in a clean project directory, tracked dependency checks, recursive axiom audit of all 786 declarations by defining module, independent per-module replays and fresh kernel replay of the entire root. The only allowed axioms are propext, Classical.choice and Quot.sound. The source scan includes the root and all 39 defining modules. No project declaration imports an unproved custom axiom.
- [unpacked.log](../receipts/unpacked.log) records the second build from a clean project directory at the exact paper path. Both builds share verified local package trees, with no prior project objects. They do not measure a cold dependency download. [reproducibility.log](../receipts/reproducibility.log) and [oleans.sha256](../receipts/oleans.sha256) record the object comparisons and hashes on the pinned Linux toolchain.
- [contracts.log](../receipts/contracts.log) and [challenge.log](../receipts/challenge.log) excerpt the separate contract elaboration and Python checks from the second build, with the overall client pass indicator. The first examples in Contracts.lean elaborate silently. The later declarations are printed for inspection.
- [inventory.log](../receipts/inventory.log) checks that the root import closure, source map, audit, kernel replay and object inventory agree. [fidelity.md](fidelity.md) records the independent mathematical review. Regeneration commands are in the [README](../README.md).
- SHA256SUMS covers every tracked file in this paper directory except itself. The package is self-contained apart from the standard Lean toolchain and pinned Lake dependencies. It leaves the root Lake package and all other formalizations unchanged.

## Reused public proofs

Moore.lean adapts the high-girth definition, splitting of walks, complementary cycle path and Moore estimate from the public VFTSpanners development at dc376e8efac8c1bc236abbe68d296060d7ba4142. The defining-module audit follows the same repository's approach. Hitting, Neighborhoods, PathEdges and the SubsetPlusTwo files adapt public SlackSparsification proofs at 3479c6c51ddf7e970f13cb263128fba8fdd36000. The selected proofs are included here, compiled and recursively audited as part of this paper. See the [license](../LICENSE). No private cross-project checkpoint is required.
