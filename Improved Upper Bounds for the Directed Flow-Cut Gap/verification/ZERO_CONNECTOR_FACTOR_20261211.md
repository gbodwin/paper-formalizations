# Half-weight conflicts across zero-weight connectors

`ZeroConnectorConflicts` allows every actual arc to have weight zero or one
half. It associates a conflict with two half-weight arcs when the first
arc's head reaches the second arc's tail through zero-weight arcs. A
guard requires that each conflict's outer endpoints form an original
threshold demand. This can refuse a graph with a shortcut or a pair
that returns to the same vertex.

Every original threshold walk contains two consecutive half-weight
traversals. On the half-weight support, a valid cut must meet every
guarded conflict. Degree prices force a factor-one cut to contain exactly
one arc from each conflict. The two color classes furnish the converse,
and taking every half arc gives factor two.

`RationalZeroConnectorFactor.evaluate` uses one original demand list,
zero-weight reachability and conflict parity. It returns the least exact
integer factor on acceptance. The companion `prepare` obtains a two-slot
family from the same guards and a single constructive parity closure.
The zero and two branches repeat a deterministic cut. The one branch
partitions the half arcs into two valid cuts. A uniformly sampled slot
gives exact marginals equal to each original arc weight times the
instance factor. One literal fair bit selects the slot and leaves the
unread tape unchanged. Empty tapes refuse.

The fixture covers all three factors, checks factors one and two against
the existing exact evaluator, exercises both bit choices and checks
refusal for a zero-weight shortcut and for an arc of weight one. The
construction applies when both guards pass. It has no full addressed
machine bit-time certificate.
