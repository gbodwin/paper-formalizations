# Additive Spanner Lower Bounds with Optimal Inner Graph Structure

This Lean project verifies the fixed-budget lower bounds in [arXiv 2404.18337v1](https://arxiv.org/pdf/2404.18337v1) with the [documented corrections](SCOPE.md). For each real C > 0 there is a constant K > 0 and a family of graphs of unbounded order n. For every competitor with at most Cn edges satisfying the indicated additive approximation, the error δ is positive and obeys the corresponding strict inequality.

| Result | Declaration in OptimalInner/FiniteMetrics.lean | Bound |
|---|---|---|
| Theorem 1.3, spanners | OptimalInner.theorem_1_3_finite | n³ < K δ¹⁷, giving Ω(n^(3/17)) |
| Theorem 1.5, emulators | OptimalInner.theorem_1_5_finite | n < K δ¹⁴, giving Ω(n^(1/14)) |

Each result has its own family and constant, both allowed to depend on C. [QUANTIFIERS.md](QUANTIFIERS.md) gives the precise finite graph, distance and route conventions.

## What was checked

[STATEMENTS.md](STATEMENTS.md) maps all 55 numbered headings and the final row of Table 5 to the source. Theorem 1.2 is external. See [INVENTORY.md](INVENTORY.md) for coverage by section, [REVIEW.md](REVIEW.md) for the comparison and [ISSUES.md](ISSUES.md) and [REPAIRS.md](REPAIRS.md) for changes to the printed proof.

The corrected supporting results use explicit feasible integer ranges. In Theorem 6.9(2) every internal visit gives f designated edges used by no other lifted path. Pruning can increase the total number of private edges. The full product statement and the Table 5 lattice count have separate proofs. The two headline theorems need only a subset of these supporting results. The dependency lists in verification/ distinguish the five proof closures.

## Reproduce from this directory

Use Lean 4.34.0 (including leanchecker) on PATH, Bash, Git, GNU sha256sum, Python 3.10 or later with assertions enabled and pdftotext from Poppler. Set packages to a directory containing the nine package directories listed in lake-manifest.json, with built objects under each .lake/build/lib/lean. Use clean checkouts of the pinned revisions or their extracted source trees with the matching name.tar.gz files alongside them as listed in verification/dependency-pins.txt. The pinned Mathlib commit is 5ed2965256430c3649e86755f9576b54eca72435. The check script creates a fresh project build and a local overlay for missing Mathlib objects. It reads the shared dependency cache and performs no downloads. Supply the exact v1 PDF separately.

~~~sh
packages=/path/to/packages
pdf=/path/to/2404.18337v1.pdf
sha256sum -c --quiet SHA256SUMS
python3 verification/register.py "$pdf"
python3 verification/source_review.py "$pdf" | cmp verification/source_review.log -
bash verification/check.sh "$packages"
~~~

The PDF SHA-256 is 740f8a77d4e72d2fd1b5c2eb99fcdb45d1d449f7edad779e0365b3f42ab72437. The source scripts verify the digest, headings, anchors and selected arithmetic. Mathematical correspondence requires separate review.

The build script checks the 60 pinned inputs, strictly compiles the 45 modules and import index, replays each module, audits recursive axioms and checks four expanded signatures. It traverses type and body dependencies independently, checks the exponent arithmetic and requests a fresh kernel replay of the complete import index. Each execution leaves its logs under a new .lake/optimal-check.* directory. The proof modules import neither audit harness. The archive omits the PDF, compiler, dependency sources and compiled objects.

## Archived evidence

After checking SHA256SUMS, run `python3 verification/receipts.py` for an offline consistency check of the recorded transcripts and five dependency lists. Only the full build above runs Lean again.

The recursive audit includes all 1,740 project declarations, including private and generated ones. A second traversal visited 14,163 declarations in total and followed 274,650 constant references. The only axioms encountered were propext, Classical.choice and Quot.sound. In verification/receipts/dependencies.log each NODE row lists a project declaration and its direct references to other project declarations. The RAW row gives the full traversal totals. The spanner and emulator closures contain 910 and 468 project declarations, with 250 shared. The other 612 declarations were audited as well. The full product, original walk comparison and Table 5 closures contain 748, 733 and 28 project declarations respectively.

The source comparison received a separate read-only review by another model agent against the v1 PDF and the 60 inputs listed in verification/inputs.sha256 (manifest SHA-256 8ff8f331c61bd95d74dc54e7195ca8209a4bfbb443d886cee24d42fbfa4dca9f). This review covered the corrected scope, fixed-budget quantifiers, each numbered item and the Table 5 count. It distinguished chronological crossing sections from the general source-time partition. The replay tool uses the Lean kernel. The mathematical review and machine checks address different questions.
