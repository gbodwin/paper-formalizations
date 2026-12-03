# Direct demand arcs and least feasible cuts

Every actual arc that is itself a nonself demand belongs to every
feasible edge cut. For nonself demand lists, every other arc can be
omitted from some feasible cut. The check deletes the compulsory arcs
and tests reachability for every demanded pair. It accepts exactly
when a feasible cut is contained in all feasible cuts. On acceptance
that cut minimizes cost for every nonnegative price vector.

The original binary edge-input entry emits a framed cut and preserves
all tape bits on acceptance. It declines a malformed source, a self
demand, or a demand still connected after the deletion. The caller can
use the general solver on inputs that the shortcut declines.

For threshold demands the same check can emit a one-member uniform
family. Each arc's inclusion probability is bounded by the original
exact factor times the actual arc weight. This uses the original graph
and total weight, including the case where the check returns the empty
cut. The exact factor enters the proof through an all-cost comparison.
The singleton algorithm needs no factor evaluation.

The native checks cover a positive-price demand, duplicates and a
detour separated by compulsory arcs, the empty demand list, three
decline cases, and accepted and declined threshold families. The
functional proof applies to the shortcut's own output. Complete
addressed-machine bit time and the unrestricted dense short-family
bound remain open.
