# Recorded work for paid-arc residual draws

The scanner uses stored binary fractions to test the actual original
arcs against the inclusive threshold 1/8. It records the comparisons
and constructs the paid mask and residual adjacency. The residual
graph uses the verified binary surplus predicate and builds the same
ordered quotas. The guard requires at least four vertices and residual
weight V > 1 with (n − 1 − |M|)(V − 1) ≤ 3/4. The difference truncates
at zero and M consists of residual arcs heavier than V − 1.

The sampler draws from the residual family before applying the paid
mask. Lean proves that pointwise mapping the family leaves the
index draw, fee and tape unchanged. Each residual quota is a singleton
or empty, so the reached lift folds over at most one residual arc.
It uses measured binary label comparisons and the original paid mask.
The sampler performs the lift only when it selects a cut.

The complete optional response agrees with the earlier original-frame
sampler for every source, trial count and literal tape. This keeps
the exact bounded-rejection law, the original demands, the original
factor and exact unread suffix under the earlier hypotheses. The
recorded bound includes parsing, binary comparisons, the reached draw
and the selected output lift. It is polynomial in the decoded
dimension, source length and numerical trial count. Structural
addressed-machine bit time remains open.

The executable checks padded equality at the paid threshold, a
selected 56-arc cut in the eleven-vertex example, bounded rejection,
short tape, a failed residual guard and malformed input.
