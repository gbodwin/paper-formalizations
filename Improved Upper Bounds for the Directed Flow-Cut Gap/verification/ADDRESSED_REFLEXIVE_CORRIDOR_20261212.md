# Use Boolean reachability for the light corridor

The light graph uses the existing charged Boolean closure with every
vertex eligible as an intermediate. The diagonal is marked explicitly
to represent reflexive paths. Lean proves exact agreement with the
reachability table used by the rational corridor.

The new preparation combines this Boolean table with the exact original
distance-one demand mask. Its corridor and support-search decisions
match the earlier preparation. The budget includes the reached
Boolean closure, diagonal checks, original distance table and the
remaining support search. The native fixture exercises directed
reachability, the reflexive diagonal, and nonempty and empty corridors.
