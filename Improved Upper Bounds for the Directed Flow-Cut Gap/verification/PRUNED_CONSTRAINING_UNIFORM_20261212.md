# Inclusion-minimal choices for the constraining-arc uniform search

The positive-constraint branch now enumerates families using the inclusion-minimal eligible original-demand cuts. Each cut from the existing existential family contains such a cut. Replacing the cuts one at a time preserves the list length and weakly lowers every arc frequency. Lean therefore verifies the same horizon and marginal upper bounds for the pruned search. The zero-constraint singleton branch is unchanged.

The specialization to the paper's least universal factor at the original total weight supplies the validity hypothesis of the uniform search. Its horizon is one plus the number of positive nonloop arcs whose doubled cap is below one. The search takes the factor as an argument in this specialization.

The exact native fixture evaluates a five-vertex path with four quarter-weight arcs. Its four inclusion-minimal choices each have one arc. The returned list has four cuts, respects all original demands, and meets each doubled marginal cap. The remaining tuple search and original-demand inventory are still exhaustive.
