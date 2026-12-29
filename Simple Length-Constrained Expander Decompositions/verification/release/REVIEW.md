# Independent source and axiom review

**Pass for the corrected paper at proof commit `29c1ef8a4300cff8d50a72be94d6612dffd2ef20`.** A distinct read-only Codex reviewer compared [arXiv v1](https://arxiv.org/html/2510.10227v1) with the [34 numbered entries](INVENTORY.md), their internal arguments, the [correction ledger](../../CORRECTION_LEDGER.md) and the Lean sources. The reviewer found no remaining substantive discrepancy or author decision under the approved corrections.

## Mathematical findings

* **A.1.** The two role-specific injections exist by the separate row and column budgets. They yield a genuine undirected matching. For each ordered pair (u,v), including u = v, [approved_A1](../../LengthExpander/ApprovedMatching.lean) identifies the matching edges between its outgoing and incoming fibers with the individual demand units. Their number is exactly Dᵢ(u,v).
* **A.2.** [approved_A2](../../LengthExpander/ApprovedMatching.lean) establishes the real threshold with reverse stage labels for the full 2N-vertex union and every induced graph on N vertices selecting one role per copy, fixed across the stages. Each stage uses the actual prefix for nearness and the subsequent lengths for strict separation. The combined source reference spans printed pages 13–14.
* **A.3–A.7.** The child pairing proof takes rooted child sets as input. The counting bound holds for arbitrary perfect matchings on augmented child sets. Multiplicity layers retain the 1/(4α) coefficient for repeated inputs. A.7 uses stagewise witnesses, distinguishing the sum of the supplied masses from the sum of maxima. In this setting the stage geometry prevents repeated edges. The resulting single nonempty layer, if any, respects both budgets.
* **4.2.** The same allocation and [layered demand](../../LengthExpander/AppendixProposal.lean) support both A.7 bounds. Role selection and [layered_volume](../../LengthExpander/AppendixBridge.lean) give M ≤ 4KW using the forest cap only at N. Scaling costs at most 2T. This preserves the exact loss 8α(N,s) T/M for M > 0. The [earlier proof](GENERIC_PROOF.md) independently gives this conclusion.
* **Main theorems.** The approved rounded exponent and the two precise zero exceptions in Definition 2.13 stand. The metric scales and integer strengths are preserved. See the [source review](SOURCE_REVIEW.md) for the conventions at zero volume, empty graphs, finite lists and small output slack. External algorithmic and flow claims and the cited Nash–Williams equivalence are outside the Lean development. The inventory distinguishes mathematical checks, formal proofs and counterexamples to uncorrected text.

## Verification evidence

The reviewer checked all 71 proof input hashes against the proof commit and confirmed that the 58 earlier modules are unchanged. A clean build with Lean 4.34.0 and the pinned dependencies compiled all 59 modules. The reviewer inspected [Lean's recursive axiom collection](../Audit.lean) and a [direct dependency traversal](DirectAudit.lean) of the checked kernel environment. Both started from all 773 project declarations. The direct traversal reached 21,346 constants. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The reviewer performed no proof edits or compilation.

The new module had passed kernel replay during this source review. Full individual replay and fresh root replay were still running then. The final logs are separate evidence. The [validator](validate.py) checks the proof pin, input hashes, exact module coverage, completed replays, audit totals, all 34 inventory entries and finite checks.

[Clean build](clean.log) · [Individual replays and recursive audit](replay.log) · [Direct traversal](direct.log) · [Fresh replay](fresh.log)

| Reviewed artifact | SHA-256 |
|---|---|
| ApprovedMatching.lean | 829fff5ecfc6c48f4eb296b6cb2b8af0280163d397af1f03f5fb57468a2f61de |
| sources.sha256 | 8aa198334d9199390f985808febe351963fae71a5bcead4b7e7792e5df1b43e2 |
| CORRECTION_LEDGER.md | 0c5bcc698c2a6b598a86619e4cd4247a5e6308f3655df3f8c599ce30f65a2fe8 |
| inventory.json | 4097dea3c43aae14b9b9c804f54efb965e00994c08a06ab236b8d2ad93157adf |
| arXiv v1 review rendering | 76acc7d90e59c9e1cfaafa0d81db211066444c041fa3ca50aa04459fd87524de |

The last hash identifies the rendered review text, including rendering metadata. The raw HTML and PDF digests in [SOURCE.json](../../SOURCE.json) are inherited from the earlier checkpoint.
