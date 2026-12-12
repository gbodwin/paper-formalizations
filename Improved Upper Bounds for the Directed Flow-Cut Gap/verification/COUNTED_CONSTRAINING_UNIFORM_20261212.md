# Uniform search by constraining-arc counts

At a supplied valid factor, the search uses one representative per vector of marginal counts on positive nonloop arcs with doubled cap below one. It tests successive positive horizons and returns a feasible uniform family of at most one plus the constraining count. Every cut meets the original demands. The unconstrained eligible arcs satisfy their caps automatically, and the other arcs never appear in the selected cuts.

If there are c constraining arcs and q inclusion-minimal eligible cuts, the number of candidate extensions before merging equal vectors is at most (c+1)² q (c+1)^c over all tested horizons. This upper bound counts repeated construction for each horizon. Inventory generation, per-extension computation, merging, host memory operations, and the computation of a valid factor have separate costs.

The executable fixture checks a seven-vertex path with six one-sixth arcs and supplied valid factor one. It returns three valid singleton cuts and verifies the cap of one third for each arc. The factor validity hypothesis is available for the paper's original-total least universal factor. The unrestricted dense horizon and efficient general computation remain open.
