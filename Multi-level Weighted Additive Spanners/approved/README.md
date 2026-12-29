# Multi-level Weighted Additive Spanners

[Lean formalization] · [arXiv:2102.05831v3](https://arxiv.org/pdf/2102.05831v3) · Private mathematical release

**The numbered results retain their conclusions.** This edition includes
the approved schematic Figure 1, the Section 2 skip, the integer domain
for Theorem 5 and simple path extraction for Section 5. The current
[CROSSWALK.md](CROSSWALK.md) supersedes all earlier release decisions,
including the pending-caption text in the archived supplement.

![Figure 1, showing totals of 57 and 52](Figure1.svg)

The upper selection of nine edges shares one edge with the grid below.
Its eight additional edges raise the lower count from 40 to 48.
The comparison selection is contained in the grid. The illustration
establishes the arithmetic **57 > 52**. It specifies no input instance
and makes no claim of feasibility or optimality.

## Verification boundary

* Section 2 skips a pair already covered within +2W. It retains the
  original threshold and purchase test. The all-runs bound is
  12n√(sW) ≤ 12nW√s. Corollary 2 uses a proved amplified preparation
  for +6W. Theorem 4 retains its exact oracle assumption. Theorem 6 and
  Corollary 7 retain their positive decay assumptions.
* [THEOREM5.md](THEOREM5.md) gives the alternate Las Vegas argument for
  the original Õ(n/√|S₁|) bound with exact additive allowance 2W on
  positive integer lengths, W = O(log n). It allows disconnected
  inputs, repeats and arbitrary finite levels. Trivial tails receive
  no edges. Lean proves correct outputs, vanishing survival probability
  and bounded expected sampling work. The expected polynomial bit-time
  implementation is a written proof. There is no deterministic
  worst-case runtime guarantee over random streams. No unrestricted
  positive-real version of Theorem 5 is asserted.
* Section 5 keeps the binary constraints. For distinct reachable
  demands, each feasible support contains a simple directed path.
  Removing other arcs preserves feasibility and the installed cost.
* **Historical experiments are unreproduced.** The available files
  include 1,920 small and 34 large graphs. Another 3,966 large graphs
  are absent. Every available graph has some weight above 10.
  Historical inputs, preprocessing and outcome records are incomplete.
  No guarantee about CPLEX outcomes, measured ratios, trends or timings
  follows from the Lean proofs. See the source ledger for additional
  discrepancies, cited results and implementation distinctions.

## Immutable proof inputs

The exact caption supplement includes the exact integrated mathematics
archive. Both original receipt files are preserved. Their filenames
describe the original flat deliveries. Use the verifier below to check
the same receipt entries against the nested files.

| Input | SHA-256 |
|---|---|
| Caption supplement | `032e0c84e5779bcd99d0282eeda7ab2d6ce284ae574d69bd5aa179a0d864a00a` |
| Integrated mathematics | `eb539fa7161e9e644c2b6dca46a88bfa1a44945a9f5f88c2aa045f6fd4ac087a` |

No proof changed at this gate. The recorded strict Lean 4.34.0 runs
used recursive axiom checks restricted to propext, Classical.choice
and Quot.sound. The main run checked 2,447 declarations and replayed
2,444 logical roots with 21,995 constants in a fresh kernel. The three
excluded roots were compiler-generated recursion helpers. The separate
Figure 1 replay checked 36 roots with 8,520 constants. The two audits
overlap and must not be added. The figure and the proof have received
independent mathematical review.

## Offline verification

Run these commands with Python 3 and assertions enabled in the release root.

    sha256sum -c SHA256SUMS
    python3 gate.py
    python3 package.py /new/path/to/reproduction.zip

The gate reads every nested manifest and both prior receipts. It checks
the approved caption against its reviewed wording, verifies the diagram
by reconstructing the edges from the vector coordinates, and checks the
saved proof logs and evidence boundaries. It does not invoke a compiler.
Repack with the same Python and zlib for identical compression. The
recorded package uses Python 3.12.14 and zlib 1.3.2.

To repeat the proof checks, unpack the caption ZIP. Unpack the integrated
ZIP inside it and follow its README to build the pinned revision 7 base
and verify the main extensions. Use that same base for the caption
verifier as described in its README. Both archived READMEs retain their
original dates and status language. Read the present release ledger for
the approved status. The optional historical inventory uses separately
held, hash-identified local research records. It never executes the
historical repository programs.
