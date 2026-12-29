# Spanning Adjacency Oracles in Sublinear Time

Greg Bodwin and Henry Fleischmann · [arXiv:2308.13890v4](https://arxiv.org/pdf/2308.13890v4)

[Browse all 43 results](RESULTS.md) · [Scope and corrections](SCOPE.md) · [Source ledger](source-ledger.csv) · [Independent review](evidence/CP90/Fidelity.md)

This standalone Lean 4 project contains 784 proof modules and 2,522 named proofs. The links in the result index lead to the Lean declarations. The ledger records how the statements compare to the paper. The original proof and dependency tables are stored losslessly in [compressed parts](evidence/packed/index.json).

## Reading the results

- For Theorem 2.6, the review addendum credits [Yanyu Chen and Yu Chen, §§2.1–2.2](https://arxiv.org/pdf/2610.42067v1#page=5) for the component potential based on maximum original degree, the crossing comparison and the disjoint internal-neighbor count. The Lean proof derives the comparison by direct insertion into clipped subsets sampled without replacement. It uses the logarithmic threshold in the ledger.
- The spanning subgraph algorithm and lower bounds are indexed under Theorems 1.1, 3.1 and 3.2. The proofs of the ordinary and connected worst-case bounds use their own simple-graph constructions. The exact distribution attributed to [23] remains unverified and unused. The separate conditional comparison is identified in the ledger.
- On [page 18](https://arxiv.org/pdf/2308.13890v4#page=18), a uniform row sample clipped to degree d>0 includes a specified incident edge with probability min(1,k/d). The corrected dense-regime estimate is an upper bound. See [Sampling.joint](Review89/Joint.lean).
- On [page 25](https://arxiv.org/pdf/2308.13890v4#page=25), the universal weighted scanning assertion was removed. Section 6 stays unweighted. The separate weighted examples and restricted probe bound are supplementary mathematics.
- The ledger distinguishes ideal experiments, finite-bit implementations, the word-cost model, and parameter corrections. Historical checkpoint identifiers in the evidence describe review stages. The source PDF controls original wording.

## Checking the project

Run these commands inside this directory. Python 3.11 or newer suffices for the offline manifest and dependency checks.

    sha256sum -c SHA256SUMS
    python3 -B verify.py

For a new strict compilation, kernel replay and recursive axiom audit use Lean 4.34.0 at commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b and the packages pinned in lake-manifest.json. In a fresh copy, with Lean and Lake installed, one setup is

    lake exe cache get
    export SHARED_LEAN_PACKAGES="$PWD/.lake/packages"
    python3 -Bu recheck.py

The script expects compiled dependencies and leanchecker on PATH. It uses a new _recheck directory. A prebuilt matching dependency tree can also be supplied directly. Only propext, Classical.choice and Quot.sound are allowed in the recursive audit. Repository-root CI has an explicit list of other paper libraries. Run the commands here to check this one.

## Recovering the evidence

To restore all 813 files of the reviewed CP90 source edition, including the original proof list and project dependencies, choose a new directory and run

    python3 -B verify.py --restore ../cp90-restored

The default verification command performs the same reconstruction in a temporary directory. It checks the compact manifest, joins the numbered Base64 parts, decodes their XZ streams with the Python standard library and checks every file against the original SHA-256 manifest. Then it runs the original verifier. The two tables are proofs.csv and evidence/project-dependencies.tsv under the restored directory. Keep raw line endings to reproduce the digests.

The reference source commit is 4c7680febc2de3e733e3478dce6480db61869439 and its paper subtree is 47fa1f823eb991e224fda8a5c188e92230086041. These are local provenance identifiers. Only the packaging changed. All Lean files, toolchain pins, scope, source ledger and review records retain their original bytes. Historical replay receipts cover the 770 main modules and both seven-module supplements. Only the supplements were freshly replayed at packaging. The full standalone recheck command above is available for independent reproduction.
