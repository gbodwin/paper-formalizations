# Build the demand corridor with Boolean products

For supplied light adjacency, reflexive reachability and ordered
threshold demand matrices, the construction keeps each actual light
arc (u,v) when some demand (s,t) has a walk from s to u and a walk
from v to t. It computes this predicate with two Boolean products
using a shared transposed reachability matrix.

Lean proves each Boolean product has the stated witness, then proves
equality to the existing conservative corridor when the two supplied
tables match the referenced reachability and ordered demands. The
modeled budget includes array reads, both early-ending scans, the
transpose, intersection and materialized rows. Upstream construction
of the supplied reachability and demand tables remains separate.
The fixture verifies the retained arcs and a separate unreachable
graph, together with their budget checks.
