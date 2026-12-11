# Measure inclusion-minimal cut pruning separately from trie work

Candidate cuts retain their ordered coordinate lists through the
inclusion-minimal filter. Each list comes from a disjoint subsequence
of the distinct component coordinates. The measured proper-subset
test checks inclusion by reached equality visits, then compares list
lengths. Lean proves the filter agrees exactly with the older finite
set filter, including candidate order. The aligned original-demand cuts,
tie choices and binary trie key fee agree with the earlier minimal
inventory optimizer on every input.

For `m` original candidates with at most `r` listed arcs each, the
recorded pruning charge is at most `m*(m*(r*(r+1)+2*r+2)+1)`. This
covers reached element comparisons, list length visits and branch
decisions under the specified work model. Coordinate equality and
numeric comparisons are abstract measured operations. Candidate
generation, scoring, alignment and complete addressed-machine bit time
remain separate.

The native chain keeps three of seven candidates and the exact four
original cuts at ratio 3/2, with 202 pruning units and 3,534 trie key
units. The certified paid singleton uses nine pruning and six trie units.
