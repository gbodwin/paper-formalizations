# Corrected Light EFT runtime continuation

## Verification target

Baseline `bb3638534dede704b19e57e92124e702546a55ed`, tree
`086cce6d43d07fc52e24717a706e6aa55a10f02e`. All Lean module names below
are in the LightEFTSpanners library. This document states the target and gaps.
Only statements with successful Lean receipts count as checked results.

The source is the Nov 16 Overleaf revision of *Fault Tolerant Light Spanners -
corrected lower bound*, main.tex revision 01660676ce28f9300000003849059c3.
Theorem 13 is labelled thm:alg-polytime. Algorithms 2 and 3 use alg:ftpoly
and alg:polymultitree. The handoff limits this randomized verification to
the corrected simple-graph model for f ≥ 2. The separate bounded-f discussion
and native multigraph theorems do not expand that domain.

For every valid list of m records (unique natural ID, endpoints in Fin n,
positive normalized rational weight, distinct endpoints, distinct unordered
endpoint pairs), interpret G by the unordered keys. The weight table is
zero off G. Disconnected graphs, empty lists and ties are allowed. The
output must retain original IDs. For natural k ≥ 1, f ≥ 2, confidence s,
rational ε > 0, and (in Algorithm 3) rational η > 0, set

* Algorithm 2 uses q = 2f and quota h = 1.
* Algorithm 3 uses q = 2f + floor(ηf) and h = 1 + floor(ηf).
* Use t = (1+ε)2k−1 ≤ (1+2ε)(2k−1), with t+1 exactly the introduction's
  extremal argument. In the body proof use ε' = 2kε/(2k−1).
* For an attained optimum R at q, bound failure of the **joint** event
  IsEFTSpanner G H w t f and competitiveLightness H R w ≤
  2 + 256 f extremalLightness(n,t+1)/h by (n^s)⁻¹.
  In regime 3 the second summand is at most 256 extremalLightness(n,t+1)/η.
  Keep Lean's zero-denominator convention. Handle n ≤ 1 deterministically.

The intended executable consumes only validated graph records, scalar
parameters and a random source. No sorted list, preserver, packing, hosts,
optimum, accuracy hypothesis or sample assignment may be final inputs.
The optimum is for comparison in the proof. Saturation q ≥ n−2 permits
returning G, avoiding enumeration proportional to a large binary q.
For sampling use the proved polynomial schedule N = 128(s+5)n+1.
For a finite fair-bit implementation the target is N at confidence s+1
and a separate rejection-failure budget ≤ n^−(s+1) when n ≥ 2.
A block for one Bernoulli trial uses independent binary words of width
ceil(log₂ f), rejecting words ≥ f and testing zero on acceptance. Allocate
disjoint blocks by candidate, host, repetition and original edge. Prove
the resulting law agrees with the state-clipped independent law on success
and bound the unconditional failure event. No modulo shortcut.

## Proof interfaces and gap inventory

| Stage | Existing declarations | Obligation |
|---|---|---|
| Statements | CorrectedIntroVoting, algorithm_two_two_approximate_high_probability and algorithm_three_two_approximate_high_probability | Preserve both parameter substitutions and output guarantees. The exists_algorithm_* versions pick a minimum by existence. |
| Rational specialization | CorrectedRuntimeIntroGuarantees, exists_two_approximate_seed_intro_high_probability and introStretch_le_twice | Combine the introduction stretch with the polynomial repetition schedule. |
| Raw graph and ordering | SeededGreedy.input filters LightSpanners.greedyInput. CorrectedVotingOutput and CorrectedVotingOutputWeight use membership, nodup and input_sorted. | Generate descending records, with equal weights in original order. The tail-first loop processes ties in reverse input order. Prove the guarantees for this order. A permutation alone would not imply output equality. |
| Seed | CorrectedRuntimePolynomialGuarantees.exists_measured_two_approximate_seed_high_probability takes hQ and happrox. ConnectivityOptimum.exists_minimum_preserver gives the comparison witness. | Implement and charge a q-preserver with weight at most twice every minimum. The citations are Dinitz, Koranteng and Kortsarz, Relative Survivable Network Design (2022), and Dinitz, Koranteng, Kortsarz and Nutov (2023), based on Jain. |
| Packing | CorrectedVotingHosts.exists_voting_forest_hosts uses the doubled subdivision, exists_simple_eulerian_forest_packing, exists_projected_forest_family, componentEligible and componentHost. | Implement the Chekuri–Shepherd packing or a proved substitute, returning q+1 acyclic subgraphs of Q, connecting each missing edge's endpoints in each forest, congestion ≤ 2. Construct and enumerate component labels. Counting leaves ≥ q+1−2f = h unaffected hosts. |
| Sampling | CorrectedVotingFreshTapes.assignment_update_prefix, execution_inaccurate_probability, CorrectedVotingPolynomialSamples.polynomial_inaccurate_probability | Supply the independent 1/f trials and prove tape use, adaptation, and total error. Accuracy 1/16, vote threshold 1/8, exponent N/128. |
| Measurement | CorrectedExecution.assignment_run_spec gives equality for any supplied list and complete host enumeration. CorrectedRuntimeSampleVoteExecutable.represented_vote_correct relates encoded records to the rational vote. | Pay for materializing records, all data structures and accesses, arithmetic, tests, bits and output. Join the measured run to the same graph event. |
| Final checks | scripts/CorrectedLightEFTCheck.py, scripts/CorrectedLightEFTAudit.lean | Strict aggregate compile, singleton replay, recursive actual-owner, type, body and axiom audit, independent semantic review, exact-commit CI where available. |

## Cost model and verification rules

Count list reads, equality tests, rational comparisons and cell allocations
in deterministic preprocessing. To establish bit complexity, refine each
charge using bounded binary IDs, endpoints, numerators and positive
denominators, with address lengths derived from storage. Charge copying by
bits moved, addition and comparison by operand widths, and multiplication
and division by schoolbook quadratic bounds. Prove distance widths, e.g.
by scaling by a common product of denominators and bounding walk lengths.
Charge random bits and every counter update. The target is polynomial in
n, m, numeric confidence s and the binary lengths of input numbers.
A polynomial in numeric s is not a polynomial in log s. The controller's
current loop budget uses unit-cost tables and sets and cannot certify this
target on its own.

Use the pinned lockfile, Lean 4.34.0 commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b,
mathlib 5ed2965256430c3649e86755f9576b54eca72435. Follow CORRECTED_LIGHT_EFT.md.
Keep one compiler, a shared lock, 64 MiB process stack, at least 8 GiB
available at admission, and only propext, Classical.choice and Quot.sound.
Do not reuse receipts across changes to their inputs. Historical checkpoints
are excluded by the documented sparse checkout. Progress weights are
10/10/20/20/15/15/10 for contract, records, seed, packing, randomness,
composition and final review. They measure this continuation only.
