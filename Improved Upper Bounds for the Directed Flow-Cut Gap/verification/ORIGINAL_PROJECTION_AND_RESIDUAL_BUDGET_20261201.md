# Original-input projections and residual-budget sampling

## Projected vertex and edge solvers

`AddressedSampleFramePairedWires.vertexWithProjectionSourceControls` and
`edgeWithProjectionSourceControls` start at the charged original parsers and
use the canonical binary fractional plan. The rounding executor runs the
addressed shortcut, chain, and final pullbacks. Fixed binary machines compute
the final comparison row counts and field widths from the literal source
length. For length `L`, the counts are `L` for vertex and `2L+L²` for edge,
with width `L+1` in both cases.

For every input and tape the new entry returns the same optional cut or
infeasibility result and exact unread suffix as the corresponding
`AddressedBinaryPairedWires` entry. The work theorem bounds the recorded charge
by a polynomial in source length plus the numerical confidence parameter.
The new comparison-dimension computation is for the final paired selection.
The per-mode solver still uses the earlier canonical widths, and the
structural bit-time analysis of the remaining inner operations is open.

`AddressedProjectionSourceValidity` proves integral cut output for a valid
parse, a feasible fractional comparator, and sufficient tape. The edge proof
also restricts the mask to original arcs. The fair-tape result follows for the
prescribed finite tape length after a valid parse. In the uniform price bound,
the fractional comparator is feasible and the exponent slack is positive.
The [original-wire fixture](AddressedProjectionSourceControlsPairedWiresSmoke.lean)
checks the whole vertex and edge masks, exact unread suffixes, and parser-only
charges for rejected inputs.

## Residual original-budget edge families

Write `W` for the original arc-weight sum, `α = efg(n,W)`, and `q` for the
paper's drop-and-double lengths. For a certified integer lower bound
`ℓ ≤ α`, every actual arc in `H = {e | ℓq(e) ≥ 1}` pays for itself. If the
`q`-weight of `G − H` is at most `W`, the factor at the original budget
applies to the residual graph. Adding `H` to the residual cut preserves
feasibility and the price guarantee. Consequently the rational uniform family
has horizon at most `2n·size(ceil(n(2W+n)))+1` with original marginals at most
`8αw(e)`, under this residual-budget condition and positive vertex count.

`RationalResidualGuardedEdgeWire` offers two original graph-frame entries.
The deterministic `drawSingle` returns the empty cut for `W < 1` or the
heavy cut when the residual weighs less than one. It uses no random bits,
and every successful cut has indicator at most `2αw(e)`. The general
`draw` uses the singleton list first, then the residual-budget compact
family, then the older guarded sampler. Its bounded fair-tape rejection law
holds for the selected list length, all successful cuts hit the original
threshold demands, and each original marginal is at most `8αw(e)`. The
fallback can have an arc-count horizon. Both entries derive their demands
from threshold-one distances and require an empty explicit-demand field.
Outside the deterministic shortcuts the general exact factor and priced-cut
searches remain exhaustive. The paper's polynomial construction assumes an
efficient priced-cut oracle.

The [residual-frame fixture](ResidualGuardedEdgeWireSmoke.lean) exercises a
complete four-vertex graph with actual threshold demands and original weight
`21/4`, and a three-vertex graph of original weight `8/5` and residual
weight `6/5`. Both are outside the older size-based guard. The latter
constructs 31 cuts and the tested draw consumes five bits, preserving the
literal suffix. The fixture also exercises the small-budget empty cut and
distinguishes frame rejection from failure of the singleton condition.
