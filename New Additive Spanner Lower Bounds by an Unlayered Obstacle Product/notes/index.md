# Numbered correspondence

The [124R crosswalk](../CROSSWALK.md) connects these statements with the [new proofs](additions.md) and [supporting claims](claims.tsv).

The [versioned PDF](https://arxiv.org/pdf/2207.11832v2) uses printed page numbers. Follow the Lean links for precise hypotheses and see [scope and corrections](scope.md) for differences in statements and proofs. Several results share a stronger proof.

| Item | Page | Lean declarations | Reading guide |
|---|---:|---|---|
| Definition 1 | 1 | [Spanners.Multiplicative](../Unlayered/Spanners.lean#L15) · [RealStretch.Stretch](../Unlayered/RealStretch.lean#L8) | Multiplicative stretch |
| Definition 2 | 1 | [Spanners.Additive](../Unlayered/Spanners.lean#L19) · [Spanners.allPairs](../Unlayered/Spanners.lean#L26) · [RealErrors.Meets](../Unlayered/RealErrors.lean#L7) | Additive error on every pair |
| Definition 3 | 2 | [Spanners.PairwiseAdditive](../Unlayered/Spanners.lean#L23) · [RealErrors.Meets](../Unlayered/RealErrors.lean#L7) | Additive error on the given ordered pairs |
| Definition 4 | 9 | [Base.Strong](../Unlayered/Base.lean#L7) · [Sectors.signed_example](../Unlayered/Sectors.lean#L15) · [ProofArithmetic.zero_coefficient](../Unlayered/ProofArithmetic.lean#L35) | Only nonzero coefficients constrain the support. |
| Definition 5 | 13 | [Moves.IsMove](../Unlayered/Moves.lean#L10) · [MoveTypes.Classified](../Unlayered/MoveTypes.lean#L20) · [Exclusive.stationary_iff](../Unlayered/Exclusive.lean#L83) | A nonempty piece between successive input ports |
| Definition 6 | 14 | [Accounting.vector](../Unlayered/Accounting.lean#L12) · [Displacement.coordinates](../Unlayered/Displacement.lean#L13) | Outer displacement |
| Definition 7 | 15 | [Accounting.distance](../Unlayered/Accounting.lean#L15) · [Displacement.projection_delta](../Unlayered/Displacement.lean#L28) | Signed scalar projection |
| Definition 8 | 15 | [Accounting.unitLength](../Unlayered/Accounting.lean#L16) · [Displacement.unit_total](../Unlayered/Displacement.lean#L15) | Cost per projected distance |
| Definition 9 | 15 | [Accounting.delta](../Unlayered/Accounting.lean#L17) · [Ledger.delta](../Unlayered/Ledger.lean#L23) | Excess over the projected cost |
| Definition 10 | 15 | [Accounting.amortized](../Unlayered/Accounting.lean#L18) · [Ledger.debit](../Unlayered/Ledger.lean#L24) | Subtract the change in potential. |
| Definition 11 | 24 | [Ports.δ](../Unlayered/Ports.lean#L35) · [Displacement.proposition10](../Unlayered/Displacement.lean#L7) | Apply the scalar displacement to each coordinate. |
| Theorem 1 | 1 | [Multiplicative.theorem1](../Unlayered/Multiplicative.lean#L39) · [RealStretch.upper](../Unlayered/RealStretch.lean#L30) · [RealStretch.lower](../Unlayered/RealStretch.lean#L36) | Logarithmic stretch, upper and lower bounds |
| Theorem 2 | 2 | [RealErrors.theorem2](../Unlayered/RealErrors.lean#L37) · [PrunedResults.theorem2](../Unlayered/PrunedResults.lean#L74) · [Spanners.two_of_five](../Unlayered/Spanners.lean#L91) | Any sub-seventh additive error fails. |
| Theorem 3 | 2 | [Preservers.theorem3](../Unlayered/Preservers.lean#L52) · [Preservers.preserver](../Unlayered/Preservers.lean#L13) | Exact preservation at the square-root threshold |
| Theorem 4 | 2 | [RealErrors.theorem4](../Unlayered/RealErrors.lean#L42) · [PrunedResults.theorem4](../Unlayered/PrunedResults.lean#L75) · [Spanners.four_of_six](../Unlayered/Spanners.lean#L104) · [ProofArithmetic.infeasible_count](../Unlayered/ProofArithmetic.lean#L29) | Fixed error and feasible counts above square-root growth |
| Theorem 5 | 33 | [RealBounds.theorem5](../Unlayered/RealBounds.lean#L25) · [PrunedResults.theorem5](../Unlayered/PrunedResults.lean#L42) · [RoundResults.theorem5](../Unlayered/RoundResults.lean#L95) | The seventh-power inequality at fixed linear edge budget |
| Theorem 6 | 33 | [RealBounds.theorem6](../Unlayered/RealBounds.lean#L45) · [PrunedResults.theorem6](../Unlayered/PrunedResults.lean#L59) · [RoundResults.theorem6](../Unlayered/RoundResults.lean#L104) · [ProofArithmetic.radius_large](../Unlayered/ProofArithmetic.lean#L22) | Square-root many pairs force a gap at least the budget parameter. |
| Lemma 1 | 6 | [Main.lemma1](../Unlayered/Main.lean#L11) | An existence formulation of the informal statement |
| Lemma 2 | 9 | [Grid.canonical](../Unlayered/Grid.lean#L87) · [AngleGrid.of_angle](../Unlayered/AngleGrid.lean#L7) · [Base.endpoint](../Unlayered/Base.lean#L87) | Rays reach the target strip. |
| Lemma 3 | 9 | [GridEdges.partition](../Unlayered/GridEdges.lean#L101) · [WalkEdges.exact_partition](../Unlayered/WalkEdges.lean#L55) · [BaseCounts.pair_bounds](../Unlayered/BaseCounts.lean#L29) · [BaseCounts.edge_bounds](../Unlayered/BaseCounts.lean#L38) · [StrongUnique.strong_unique](../Unlayered/StrongUnique.lean#L26) | Finite grid counts, edge partition and uniqueness |
| Lemma 4 | 12 | [GeneralGrid.lemma4_general](../Unlayered/GeneralGrid.lean#L104) · [Arbitrary.simple_any](../Unlayered/Arbitrary.lean#L62) · [Original.lemma4](../Unlayered/Original.lean#L45) · [ConstructionAudit.incident_bound](../Unlayered/ConstructionAudit.lean#L37) | Before pruning, for every plugging bijection with a positive connector length within the subdivision budget |
| Lemma 5 | 17 | [InnerCounts.lemma5](../Unlayered/InnerCounts.lean#L9) · [Base.innerStrong](../Unlayered/Base.lean#L81) · [ConstructionAudit.largest_angle](../Unlayered/ConstructionAudit.lean#L74) | Inner vectors, cone and signed convexity |
| Lemma 6 | 17 | [InnerCounts.lemma6_pairs](../Unlayered/InnerCounts.lean#L48) · [InnerCounts.lemma6_edges](../Unlayered/InnerCounts.lean#L56) | Inner grid counts |
| Lemma 7 | 17 | [Circular.lemma7_circular](../Unlayered/Circular.lean#L62) · [Angles.lemma7](../Unlayered/Angles.lean#L59) · [Sectors.tiny_sector](../Unlayered/Sectors.lean#L22) · [LatticeAudit.short_differences](../Unlayered/LatticeAudit.lean#L38) | Uniform sector count requires the additive one. |
| Lemma 8 | 18 | [Ribbons.lemma8](../Unlayered/Ribbons.lean#L122) · [RoundScale.subdivision](../Unlayered/RoundScale.lean#L80) | Equal stripes on compatible scales |
| Lemma 9 | 19 | [RoundCounts.outer_edges](../Unlayered/RoundCounts.lean#L30) · [RoundCounts.outer_pairs](../Unlayered/RoundCounts.lean#L26) · [ConstructionAudit.outer_width](../Unlayered/ConstructionAudit.lean#L16) | Outer grid estimates |
| Lemma 10 | 20 | [PrunedRoutes.pruned_total](../Unlayered/PrunedRoutes.lean#L37) · [PrunedRoutes.pruned_partition](../Unlayered/PrunedRoutes.lean#L19) · [Original.active_density](../Unlayered/Original.lean#L32) · [RoundCounts.final_size](../Unlayered/RoundCounts.lean#L59) · [RoundCounts.pair_scale](../Unlayered/RoundCounts.lean#L17) · [RoundCounts.z_scale](../Unlayered/RoundCounts.lean#L69) · [Unpruned.live_bounds](../Unlayered/Unpruned.lean#L57) · [ComposedUnique.composed_unique](../Unlayered/ComposedUnique.lean#L145) | Combine the active vertex bounds with the counts. Connector length is rounded down. |
| Lemma 11 | 21 | [LocalMoves.lemma11](../Unlayered/LocalMoves.lean#L32) | Backward move |
| Lemma 12 | 22 | [LocalMoves.lemma12](../Unlayered/LocalMoves.lean#L38) · [IntermediateBounds.zigzag_chord](../Unlayered/IntermediateBounds.lean#L70) | Zigzag move |
| Lemma 13 | 23 | [LocalMoves.lemma13](../Unlayered/LocalMoves.lean#L44) · [ProofArithmetic.absorbs_two](../Unlayered/ProofArithmetic.lean#L10) | Forward move to another stripe |
| Lemma 14 | 24 | [LocalMoves.lemma14](../Unlayered/LocalMoves.lean#L55) · [ConstructionAudit.stationary_component](../Unlayered/ConstructionAudit.lean#L69) | Stationary move |
| Lemma 15 | 27 | [Incident.lemma15](../Unlayered/Incident.lean#L27) · [Inner.graphDistanceWalk](../Unlayered/Inner.lean#L116) · [Inner.graphDistance](../Unlayered/Inner.lean#L133) | Two supporting lines bound every inner walk. |
| Lemma 16 | 27 | [LocalMoves.lemma16](../Unlayered/LocalMoves.lean#L69) · [NegativeMove.negative_move](../Unlayered/NegativeMove.lean#L99) | Forward move within one stripe |
| Lemma 17 | 32 | [RoundDetours.lemma17](../Unlayered/RoundDetours.lean#L27) | A path with an expensive move |
| Lemma 18 | 32 | [RoundDetours.lemma18](../Unlayered/RoundDetours.lean#L33) · [IntermediateBounds.quiet_totals](../Unlayered/IntermediateBounds.lean#L45) | A path with only inexpensive moves and a foreign connector |
| Lemma 19 | 33 | [RoundDetours.lemma19](../Unlayered/RoundDetours.lean#L40) | A simple path using any foreign connector |
| Lemma 20 | 37 | [Circular.lemma20_all](../Unlayered/Circular.lean#L52) · [Shell.lemma20](../Unlayered/Shell.lean#L66) | Asymptotic size with an empty set allowed below the threshold |
| Proposition 1 | 14 | [Decomposition.decomposition](../Unlayered/Decomposition.lean#L24) · [Exclusive.exclusive](../Unlayered/Exclusive.lean#L73) · [OwnMoves.own](../Unlayered/OwnMoves.lean#L68) | Cut a simple path and classify its pieces. |
| Proposition 2 | 15 | [Totals.totals](../Unlayered/Totals.lean#L32) · [Accounting.total_delta](../Unlayered/Accounting.lean#L40) | The move differences sum to the length gap. |
| Proposition 3 | 15 | [Totals.totals](../Unlayered/Totals.lean#L32) · [Accounting.telescope](../Unlayered/Accounting.lean#L47) | The potential differences cancel. |
| Proposition 4 | 17 | [InnerGrid.equal_x](../Unlayered/InnerGrid.lean#L71) · [InnerGrid.translate](../Unlayered/InnerGrid.lean#L85) · [Widths.widths](../Unlayered/Widths.lean#L9) | The horizontal distance is independent of the source. |
| Proposition 5 | 20 | [RoundGrid.plug_iff](../Unlayered/RoundGrid.lean#L44) | Stripes agree exactly when the inner directions agree. |
| Proposition 6 | 21 | [Ports.crossing](../Unlayered/Ports.lean#L16) · [Ports.canonical_length](../Unlayered/Ports.lean#L29) | Lower and upper bounds on inner path lengths |
| Proposition 7 | 22 | [UnitLength.proposition7](../Unlayered/UnitLength.lean#L35) | Upper bound on cost per unit distance |
| Proposition 8 | 23 | [RadiusProjection.proposition8](../Unlayered/RadiusProjection.lean#L43) | Projection loss for distinct stripes |
| Proposition 9 | 24 | [Potential.proposition9](../Unlayered/Potential.lean#L59) · [Potential.pot_bounds](../Unlayered/Potential.lean#L33) | The potential span pays for at most half the gap. |
| Proposition 10 | 25 | [Displacement.proposition10](../Unlayered/Displacement.lean#L7) · [Ports.update](../Unlayered/Ports.lean#L38) · [ProofArithmetic.slope_repair](../Unlayered/ProofArithmetic.lean#L5) | Update of input coordinates |
| Proposition 11 | 28 | [Inner.delta₂](../Unlayered/Inner.lean#L97) | Vertical displacement identity |
| Proposition 12 | 30 | [Optimal.proposition12](../Unlayered/Optimal.lean#L23) · [WalkProgram.dominates](../Unlayered/WalkProgram.lean#L44) · [LPBoundary.nonsparse_optimum](../Unlayered/LPBoundary.lean#L22) | A sparse optimum for the relaxation of the walk counts |
| Proposition 13 | 30 | [Inner.deviation](../Unlayered/Inner.lean#L102) · [Inner.graphDistanceWalk](../Unlayered/Inner.lean#L116) · [LPBoundary.case_bounds](../Unlayered/LPBoundary.lean#L7) | Positive horizontal residual, covered without a sign hypothesis |
| Proposition 14 | 31 | [Inner.deviation](../Unlayered/Inner.lean#L102) · [Inner.graphDistanceWalk](../Unlayered/Inner.lean#L116) · [ZeroResidual.actual_negative](../Unlayered/ZeroResidual.lean#L79) | Negative horizontal residual, covered without a sign hypothesis |
| Proposition 15 | 32 | [Inner.deviation](../Unlayered/Inner.lean#L102) · [Inner.graphDistanceWalk](../Unlayered/Inner.lean#L116) · [ZeroResidual.strict_zero](../Unlayered/ZeroResidual.lean#L33) | Zero horizontal residual, covered without a sign hypothesis |
| Proposition 16 | 39 | [Reassign.proposition16](../Unlayered/Reassign.lean#L37) | Transfer the first family and preserve the second. |
| Proposition 17 | 40 | [Translated.sparse_solution](../Unlayered/Translated.lean#L35) · [Optimal.proposition12](../Unlayered/Optimal.lean#L23) · [IntermediateBounds.cancel_pair](../Unlayered/IntermediateBounds.lean#L97) | There exists an optimum with at most one positive variable in the first family |
| Proposition 18 | 41 | [Translated.sparse_solution](../Unlayered/Translated.lean#L35) · [Optimal.proposition12](../Unlayered/Optimal.lean#L23) · [IntermediateBounds.compress_second](../Unlayered/IntermediateBounds.lean#L104) | There exists an optimum with at most one positive variable in each family |
