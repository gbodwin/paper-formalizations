# Source-to-proof index

Line numbers refer to the pinned [v1 reader extraction](README.md#pin-and-provenance). The references below include corrected arguments and diagnostics. Each row identifies the relevant result or the supporting proof for a remark. See [the coverage notes](COVERAGE.md) for the exact hypotheses and [the supplementary discussion](SourceGate.md) for material outside Lean.

| Item | Line | Scope | Lean references |
| --- | ---: | --- | --- |
| Definition 1.1 | 53 | default edge model | [FT](VeryFaulty/Walk.lean#L53), [FT](VeryFaulty/Tree.lean#L122) |
| Theorem 2.1 | 224 | size and correctness, scan cost | [full21](VeryFaulty/Full.lean#L84), [randomized21](Ties/Full.lean#L79) |
| Lemma 2.2 | 420 | specified scan units | [lemma22_scans](VeryFaulty/Work.lean#L102), [full21](VeryFaulty/Full.lean#L84) |
| Lemma 2.3 | 422 | integer schedule | [target](VeryFaulty/Sourcewise.lean#L32) |
| Lemma 2.4 | 461 | positive chosen routes on successful hits | [lemma24](Ties/Selected.lean#L42) |
| Claim 2.5 | 510 | repaired pruning and fixed rule | [split](Ties/Round.lean#L62), [same_suffix](Ties/Round.lean#L78) |
| Claim 2.6 | 641 | internal hits, target endpoint allowed | [long](Ties/Sample.lean#L18), [with_sample](Ties/Sample.lean#L34) |
| Lemma 2.7 | 661 | prefix consistency | [full](Ties/Full.lean#L14), [same_output](Ties/Selected.lean#L49) |
| Theorem 2.8 | 671 | size, correctness and scan cost | [full28](VeryFaulty/Full.lean#L114), [low_spec](VeryFaulty/Probability.lean#L30) |
| Theorem 3.1 | 732 | exact large orders | [theorem31](VeryFaulty/Chaining.lean#L84) |
| Lemma 3.2 | 787 | B.2 repair for (3) | [lemmaB1](VeryFaulty/Comb.lean#L332), [good](VeryFaulty/Comb.lean#L152) |
| Lemma 3.3 | 826 | all core edges | [lemma33](VeryFaulty/Core.lean#L62) |
| Theorem 3.4 | 872 | direct and transfer | [theorem34](VeryFaulty/ExactPair.lean#L72), [viaB3](checks/Review.lean#L9), [viaB3](Ledger/Rates.lean#L28) |
| Theorem 3.5 | 875 | direct and transfer | [theorem35](VeryFaulty/TwoFault.lean#L97), [viaB6](checks/Review.lean#L15), [viaB6](Ledger/Rates.lean#L36) |
| Theorem 3.6 | 882 | prior review of same routed family and both earlier proofs | [audited](checks/Review36.lean#L76), [theorem36](Obstacle/Rates.lean#L35), [theorem36](VeryFaulty/OracleFamily.lean#L115) |
| Theorem 4.1 | 909 | undirected edge failures | [theorem41](VeryFaulty/WeightedUpper.lean#L63) |
| Lemma 4.2 | 912 | positive failed cost, zero-cost counterexample, separate upper proof | [lemma42_pos](VeryFaulty/Literal.lean#L87), [zero42](VeryFaulty/Literal.lean#L108), [theorem41](VeryFaulty/WeightedUpper.lean#L63) |
| Theorem 4.3 | 949 | demand indexing corrected | [theorem43](VeryFaulty/WeightedLower.lean#L30) |
| Theorem 4.4 | 974 | edge and bit bounds, compressed construction | [theorem44_edges](VeryFaulty/WeightedLower.lean#L65), [theorem44_bits](VeryFaulty/WeightedLower.lean#L116) |
| Lemma 4.5 | 1018 | directed edge failures | [lemma45](VeryFaulty/Directed.lean#L154), [upper](VeryFaulty/Directed.lean#L212), [exactCount](checks/Review.lean#L23) |
| Lemma 4.6 | 1029 | toll and scaling repairs | [lemma46](VeryFaulty/Selector.lean#L253), [directed_lower](VeryFaulty/Scaling.lean#L156) |
| Lemma B.1 | 1291 | tree arithmetic | [lemmaB1](VeryFaulty/Comb.lean#L332) |
| Lemma B.2 | 1412 | at most h cuts | [good](VeryFaulty/Comb.lean#L152) |
| Lemma B.3 | 1540 | one fixed family | [lemmaB3](Auxiliary/Family.lean#L26) |
| Lemma B.4 | 1566 | identified leaves | [lemmaB4](Ledger/Identify.lean#L106) |
| Remark B.5 | 1624 | arithmetic consequence of B.1 for fixed height, historical discussion external | [lemmaB1](VeryFaulty/Comb.lean#L332) |
| Lemma B.6 | 1640 | fixed demand set, strict gap | [lemmaB6](Auxiliary/Demands.lean#L67), [sparse_failure](Auxiliary/Demands.lean#L81) |
| Lemma B.7 | 1673 | T¹ and spacing, T² sites separately, general tree consequence in review | [lemmaB7](Ledger/Good.lean#L60), [lemmaB7_all](Ledger/Good.lean#L81), [complete](Ties/Greedy.lean#L67) |
| Lemma B.8 | 1805 | prior review of original existential statement, extended routing | [lemmaB8](Switch/Family.lean#L8) |
| Theorem B.9 | 1862 | budget form implies bound at actual order | [theoremB9](VeryFaulty/Product.lean#L136) |

## Other source claims

- **L87–88 undirected only** · [theorem41](VeryFaulty/WeightedUpper.lean#L63), [no_linear](Detour/Lower.lean#L113)
- **L123–127 error tradeoff** · [linear_error](Conclusions/Tradeoff.lean#L53)
- **L137–149 space units** · [one_fault](Conclusions/Records.lean#L38), [charge](Conclusions/Digits.lean#L165), [audited](checks/Review36.lean#L76)
- **L739–740 deterministic hitting steps, supplied families** · [hits](checks/Review2.lean#L86), [suffixRound](checks/Review2.lean#L115), [neighborhood](checks/Review2.lean#L124)
- **Appendix A unweighted upper EFT and VFT** · [full21](VeryFaulty/Full.lean#L84)
- **Appendix A weighted undirected EFT** · [pairwise](VeryFaulty/WeightedUpper.lean#L78), [theorem43](VeryFaulty/WeightedLower.lean#L30)
- **Appendix A weighted directed EFT** · [upper](VeryFaulty/Directed.lean#L212), [directed_lower](VeryFaulty/Scaling.lean#L156)

## SHA-256 of reviewed inputs

- Coverage ZIP `4fce78aeee5a557eb899c5010043f90659edc6b7bae47d7250da04270b81376c`
- Source supplement ZIP `f7be1e3075a271b4c52824ef1aa9ff95a89685b37eff0d60c0c5d92ad55be74f`

Use [SHA256SUMS](SHA256SUMS) to check this directory. The ZIP hashes identify the prior packages. The proof files are unchanged.
