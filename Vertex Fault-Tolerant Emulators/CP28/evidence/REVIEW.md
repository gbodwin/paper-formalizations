# Mathematical review record

Private review of the emulator-only candidate against arXiv 2109.08042v2, 28 December 2026. This record summarizes the independent checks. It is separate from Lean compilation and kernel replay.

## Numerical statement and scope

An independent reviewer compared Paper.lean, Dependence.lean, EventualGirth.lean and their dependencies with the pinned reader extraction. The reviewer confirmed the explicit factor 2^(64k⌈log₂(k+1)⌉), including the effect of using 2kf in the efficient algorithm. For fixed k the parity exponents of f and the n exponent are unchanged. The reviewer distinguished the original existential weighted gate from the efficient corrected sublevel test. The latter uses grouped ordered walks and bounded random bits and has a polynomial bound in the formal work model. The original exact test is not being represented as efficient.

The reviewer checked that AllOrdersGirth asserts girth at least 2k+2 at every sufficiently large exact order. The threshold max(6,4N₀²) works uniformly in f and preserves 64kC in the denominator. The separate all-n≥6 bound has denominator 64k max(C,N₀²). The condition on order coverage strengthens the literal infinite-family wording. The author approved that condition on 27 December and the explicit dependence on k on 28 December. The statements use these qualifications openly.

## Independent checks of the additions

- **Algorithm 1.** The reviewer compared PolicyTightRecord, PolicyPathAndBonus and PolicyJointEstimate to the fixed scan and PolicyOriginal. The simultaneous path and link estimates use the selected witness, with unit coefficient on d² times the spanner count even if both orientations are counted. The exceptional event is per fixed deterministic selector. No tape-dependent policy or private-memory policy is covered.
- **Algorithm 2 and Lemma 3.3.** The reviewer compared RuleCounting with QuotaOnline, CheckpointTwenty and VarChargeTests. The four trial conventions retain the ordered first-completion quota. Charging a reversed trial preserves its support and its usefulness. The count concerns ordered lists and does not assert nd^k separate reversal classes. The density, quota and failure bounds agree with the earlier result.
- **Additional source claims.** The reviewer checked the fixed-price inequality, canonical repricing, the three-node cut and the lower bound for all graphs of minimum degree f with finite edge weights. Both additive lower bounds are worst-case results, with the +4 result conditional on the same k=3 girth supply.

The independent reviewer reported no substantive error in these checks. The conclusions do not assert the validity of the refuted intermediate bounds.

## Computational evidence

The deterministic enumeration in verify/smoke.py compares local eligibility up to reversal against direct vertex enumeration for all 1,956 nonempty ordered histories on four vertices. It also checks balanced trial fibers and 120 small weighted scans. These examples are regression checks. The actual general statements are checked by Lean.

The verification script inspects each declaration defined by the paper project and recursively collects its axioms. Exact.lean records excluded compiler-generated recursion helpers, rejects any other nonlogical project root, checks that no excluded helper occurs in a replayed dependency and replays the full logical closure in an empty kernel. The machine-readable verification record supplies the exact counts.

## Second review of the source crosswalk

A separate reviewer checked the README and crosswalk against the pinned text and relevant declarations. The reviewer found no material overclaim and requested three clarifications. The final crosswalk labels the source digest as a pin, cites Gadget.genericLengthThree and Gadget.exactFinal for the specific legal queue and bucket width in the Lemma 3.5 obstruction, and cites Stream.binary_close for the dyadic approximation in the computational variant.
