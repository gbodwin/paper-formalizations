# Independent source and axiom review

**The independent skeptical review passed for the approved changes and the main theorems at proof commit `4a372802f756fe7471088509ddcb42e9d8b3c449`.** One substantive change still needs authorization in [Definition A.1 and the corresponding graph orders in Lemma A.2](../../CORRECTION_LEDGER.md). The proof of the alternative is complete. No additional main-theorem change was identified.

A distinct read-only Codex reviewer compared the [rendered arXiv v1 source](https://arxiv.org/html/2510.10227v1) with [all 34 numbered entries](INVENTORY.md), their hypotheses, internal proof text and the integrated Lean sources. The reviewer confirmed all 69 input hashes and the exact 58-module index. All 56 earlier modules are unchanged. The original standalone Appendix module differs only in its import and introductory comment. The reviewer did no proof editing, builds or network operations.

## Mathematical findings

* **A.1 and A.2.** Undirected edge counts are symmetric. A one-way unit is impossible to encode. In the unit triangle every maximizing witness after the cut in the ledger is a directed three-cycle. No choice of maximizer solves this. The reverse order works on every supplied matching, on the full graph with two roles, and on every induced graph selecting one role per copy. The role selection keeps the exact N-vertex hypothesis in 4.2.
* **A.3–A.4.** Given the rooted child sets, the construction pairs the augmented sets. The counting proof holds for every supplied perfect matching on them.
* **A.5–A.7.** Frequency layers preserve multiplicity and the 4α mass inequality. The sum can exceed A on arbitrary repeated inputs. Prefix geometry prevents repetitions for cuts, restoring both budgets and strict separation. Actual and attaining versions are correctly distinguished. The reviewer confirmed the five-disjoint-edge and K(5,5) examples. The layered volume inequality gives M ≤ 4KW, preserving 8α T/M in 4.2.
* **Other scope.** The real exponent changes and the exact zero exception are preserved. Positive order in 3.4, the finite-list and positive-denominator conventions, the output formula below slack two and excluded external results remain as in the [source review](SOURCE_REVIEW.md).

## Evidence reviewed

The reviewer inspected the [clean build](clean.log), both recursive axiom methods and their results. [Lean's transitive collection](../Audit.lean) and the [direct traversal](DirectAudit.lean) each started with 770 project declarations. The latter independently traversed 21,343 reachable constants in the kernel environment, with only `propext`, `Classical.choice` and `Quot.sound`. It follows definitions, theorem proofs, opaque bodies, types and inductive constructors. Individual replay had covered both new modules before the review ended. Full [individual replay](replay.log) and [fresh root replay](fresh.log) are separate evidence collected to completion after that inspection.

| Artifact | SHA-256 |
|---|---|
| AppendixProposal.lean | cef722f95208d667ed9955d851152fdb4df2bac5c6b27cd4ba733a42e66b9a02 |
| AppendixBridge.lean | d6314775de954eb0c14c13fbdeac2675c68232cf581d7beeb3353e99d17f7cb5 |
| sources.sha256 | 7503233765ee4213b801e68d2309a6f987a29617c3c8b86c22dd2234a407de34 |
| DirectAudit.lean | 86e72a94c46ebda64c7a2153517a91451cf94138af278258c4b1c6b6c5ab5f5e |
| APPENDIX.md | 0bc173dd1c8583cf897f49c6ff2782ae97693208eb475fc23a7cf5831023afca |
| v1 review rendering | 76acc7d90e59c9e1cfaafa0d81db211066444c041fa3ca50aa04459fd87524de |
| Ledger as reviewed | 8c86b97be99745f0f43f5941dfe44cc89b7cd73f678508133746bd131018dc44 |
| Ledger after prefix clarification | 37f28213998f2cc43808366223c7ce4083d7a011c088ab82fb6050335f96ca36 |
| inventory.json as reviewed | 01c033fe11569eaedadb4633ee839e84e911e49bad0cabb0f502bc9f7355c002 |
| inventory.json after clarifications | 79371448e7ffdd30bd34d314fb216a6a660dcd9511abcee2e5456786cd95915d |

The ledger now includes the reviewer's triangle example with fractional cuts. It explains why witnesses in A.2 must be evaluated at their actual prefixes. The inventory specifies this condition, the zero-vertex case of 3.5, and the representation decision. These edits changed no Lean source. The README, validator and evidence were updated to match the integrated counts. [Earlier independent reviews](../prior-0d34694/REVIEW.md) apply to their own checkpoints.
