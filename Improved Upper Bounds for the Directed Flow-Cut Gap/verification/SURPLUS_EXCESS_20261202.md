# A sharper original-weight surplus guard

Let W be the total actual arc weight and M the original arcs with
weight greater than W − 1. Every reachable original threshold demand
path contains M. For a rational ceiling t, each nonmandatory arc
contributes at most t plus its positive excess above t. Every simple
path has at most n − 1 − |M| nonmandatory arcs, using truncated
subtraction. Summing the excess on all nonmandatory arcs bounds the
excess on the actual path.

For n ≥ 4 and W > 1, if this path-weight bound is at most 3/4,
each reachable demand forces M to carry at least 1/4 of weight.
The same mandatory-arc quotas give at most 2n uniformly weighted
cuts and marginal at most four times the original exact edge
factor times the original arc weight. When M fails the required
mass or size test, the empty cut is valid. The earlier surplus
guard is recovered by taking t = W − 1.

The original-frame sampler first checks the earlier guard and also
admits the refined guard with t = 1/(2n + 2). Lean verifies the
original demands, the exact bounded-rejection law, and the exact
unread suffix when the tape suffices. It agrees pointwise with
the earlier sampler on the earlier guard. The fixture uses an
eleven-vertex graph with 76 positive arcs, original total 6/5,
and 22 demanded quotas. The earlier guard refuses it. The
refined sampler uses five bits and keeps the exact unread suffix.

The refined test is a sufficient condition for this original-factor
horizon. The unrestricted dense case and structural bit time of
the additional guard remain open.
