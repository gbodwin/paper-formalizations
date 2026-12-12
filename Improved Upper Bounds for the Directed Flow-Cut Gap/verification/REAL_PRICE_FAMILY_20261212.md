# Real original-budget families under local reachability width

Let G be directed on n > 0 vertices, w nonnegative real, W the original
sum over actual arcs and f = efg(n,W). For an integer d ≥ 2, use only
the arcs satisfying

    2 f w(e) < 1/(d n).

Reachability below uses these arcs and includes the reflexive walk.
For each source s consider the vertices t that s can reach but that
cannot reach s. The hypothesis is that every subset of these strict
successors whose members are pairwise incomparable by reachability has
size at most d. Different sources may have different sets. No global
bound on the width of unrelated parts of the graph is required.

## Real weights

RealWidthFamily.original supplies a uniform indexed family of

    ceil(d n log(d n³)) + 1

cuts, with natural logarithm. Every cut consists of actual arcs and hits
all paths of all original threshold demands. The inclusion frequency of
each e is at most 8 f w(e). RealWidthFamily.original_law packages the
same result as a probability distribution. This includes f = 0.
Equal-weight reverse arcs suffice at d = 2 at every density. More generally,
a return walk for each tiny arc or comparability of all strict successors
per source suffices. The length is near-linear in vertices for bounded
or polylogarithmic d. The width hypothesis depends on d through the cutoff.

In the greedy reachability reduction, distinct crossing arcs with tails in
the same component have incomparable heads. Otherwise one could erase an
arc using internal travel to the other tail and a route from the other
head. Such a route cannot need the erased arc, because it would then give
a return path into the source component. Hence for c components there
are at most d c crossings. Together with the two forests this gives at
most 2(n−c)+d c ≤ d n retained arcs. Their total weight times f is at
most 1/2. Protecting these arcs suffices to restore all tiny arcs.

## The underlying price condition

For m > 0 coordinates, nonnegative real targets u and k > 0, require
every nonnegative price vector to admit a valid cut of cost at most
the dot product with u that only uses coordinates with u(e) ≥ 1/k.
RealCutPriceLaw.necessary proves that a nonempty uniform list of at most
k cuts meeting u implies this condition. Conversely RealPriceHorizon.sufficient
gives ceil(k log(k m)) + 1 cuts meeting 4 u and observing the cutoff.
This direction first truncates the targets to zero below the cutoff and
caps all others at one. The two implications have different guarantees.

## Rational computation and tests

WidthShortSearch.original applies to the existing factor-free search at
T ≥ n, T > 0 when its size test holds at coefficient 2 f. At T = d n
the width hypothesis implies this test. The program needs neither f nor a
width decomposition. At d = 2 the joint list and finite fair-tape draw
have bounds 8 f and 16 f times the original weight, respectively.
PriceWidthTransfer.accepts separately gives acceptance at width two for
the predecessor of the reported level. The two thresholds may differ.

ReachWidthCheck.exact_check verifies a decision procedure for width two.
RealPriceFamilySmoke checks all 4,096 labelled loopless four-vertex
digraphs, including the four outward stars that fail, a dense order,
two directed bipartite examples and a support restriction. Width is
sufficient only. The three-by-three example fails the width-two test yet
has just nine retained arcs for six vertices. The arguments do not give
unrestricted near-linear size at W, efficient general exact factor
computation or a complete addressed-machine bit-time bound.
