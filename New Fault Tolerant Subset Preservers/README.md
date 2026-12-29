# New Fault Tolerant Subset Preservers

Lean 4.34.0 formalization of the corrected ICALP 2020 paper by Greg Bodwin, Keerti Choudhary, Merav Parter and Noa Shahar. The [published article](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2020.15) is the authorized source. No matching arXiv edition was located. SOURCE.md preserves the original pin and the SHA-256 of the 1,166 labeled lines. No PDF byte digest was available.

## Reproduce the checks

Use the pinned Lean toolchain, Bash, Python 3 and GNU coreutils. From this directory run

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 verification/crosswalk.py
bash verify.sh
```

The full check creates a clean directory, compiles with warnings treated as errors and implicit-variable inference disabled, scans for placeholders, audits recursive axiom dependencies, checks selected dependency chains, replays each module in the kernel and tests graph computations. It uses no prebuilt paper modules. The optional crosswalk argument is the labeled extraction described in SOURCE.md. No network is needed once the toolchain is installed.

## How to read the result

Use map.tsv for all 39 numbered statements. Its references name a file followed by a declaration, which can have a different Lean namespace. There are 17 proved entries, nine qualified entries, four conditional entries, three definitions, four explicit hypotheses, one rounded cited bound and one corrected lemma. SCOPE.md explains the precise qualifications and unnumbered claims. The early vocabulary notes in SOURCE.md are superseded by map.tsv and SCOPE.md.

Use `import Approved` for all 219 modules. The 217 core modules match the reviewed revision 20 sources. Local18 adds the eight-vertex witness and the log-free comparison. Approved proves the threshold for the printed logarithmic estimate.

The offshoot endpoints in Lemmas 18 and 19 belong to the open crossing interval P(u,z). The printed estimate preceding Theorem 26 gives strict little-o when |S| / log⁴ n tends to infinity. The stronger log-free comparison holds whenever |S| tends to infinity. The theorem itself retains arbitrary target sets.

See REVIEW.md for the independent agent review, MANIFEST.json for the exact input and payload hashes, and evidence/README.md for the verification history.
