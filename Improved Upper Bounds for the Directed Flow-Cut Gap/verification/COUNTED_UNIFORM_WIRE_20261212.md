# Original-input uniform draw by constraining counts

The executable parses the original encoded rational graph and lengths, computes the least instance factor, constructs the uniform family by constraining counts, and samples it with bounded rejection from a literal tape. The input frame has an empty explicit-demand list. The graph-derived threshold demands are computed from the original lengths.

Every returned cut is valid for the original demands. With a sufficient tape, Lean verifies the exact unread suffix and the number of reads. The tape bound is the number of trials times the sampler's bit width at the uniform horizon, which is at most one plus the constraining count. The unconditional fair-tape law gives the exact rejection mass and per-arc marginals bounded by twice the original total-weight factor times the original arc weight.

The native fixture starts from the encoded four-vertex path with three one-third arcs. It checks the computed factor one and the two-cut family. The four two-bit tickets produce two valid cuts and two rejections, each leaving the appended suffix untouched. It also checks malformed input rejection. The count-based search and factor synthesis still have general exhaustive costs.
