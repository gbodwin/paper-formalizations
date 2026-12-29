# Review of the page 851 example

**Verdict.** The counts work for the stated ownership assignment and the indexed interpretation of the routing rule. The example separates the two readings of B983–1011. I would request author approval before replacing the literal fraction over distinct endpoint pairs by the indexed fraction in a claim of complete source correspondence. The numbered lemma and the main theorem do not need this change in strength.

## Counts

Let r ≥ 20 be divisible by four. Use r² matched pairs of private length-r/2 arms attached to one vertex of K_{r,r}. Choose one orientation per initial demand. The matches require all r³ arm edges, and each of the r² core edges is required by its own demand. Thus all M = r³+r² edges remain after pruning. The number of extra off-diagonal requests is r²(r−3)/2, between zero and r²(r²−1). There are p = M/2 distinct original requests.

The first floor at B563–580 is one. Under the proposed assignment every extra request disappears, each match yields r records and each core edge yields one. Now p = M records and t = 2r²+2r endpoints. Every endpoint occurs r times. Thus the second floor at B595–618 is r/4, no deletion occurs, and every endpoint gets four clones of load r/4. Assigning corresponding record groups to the same clone indices at both ends of a match realizes four different long requests per match. Every balanced assignment gives at least four and at most sixteen. Core requests remain distinct since their parents identify them.

Before the parity lift there are M+4t = r(r+1)(r+8) edges. Retaining the entire core and the 8r leaves attached to core vertices gives r(r+8) retained edges. The lift doubles both counts. At k = 1 there is just one layer. Every short request has its unique three-edge shortest path retained, and every long request misses required edges. The parity lift and both orientations multiply the distinct counts by the same factor four. With two tokens per indexed outgoing record, every record occurs and all record weights are equal. The retained edge fraction and the complete token fraction are both 1/(r+1). The complete distinct fraction is 1/5 for aligned clones and at least 1/17 for every balancing with this ownership. For d = 1/18, any e > 0 fails the distinct conclusion for a sufficiently large such r.

## What this proves

B573–580 explicitly copies pairs. B801–816 equates pairs with tokens. B944–949 distributes ownership to tokens. These passages strongly motivate indexed bookkeeping. At the same time Definition 1 uses a set, B790–794 uses a set of neighboring nodes and B998–1011 counts pairs in P′. The example has unique shortest paths, so treating paths as distinct vertex sequences also loses multiplicity. The indexed reading is natural but is not forced consistently throughout the source.

This is an obstruction to collapsing the indexed procedure to distinct endpoint pairs. The literal “different node” instruction cannot run here, since a long port has at most four distinct peers and starts with r/2 tokens. The example does not refute the conditional counting implication from valid disjoint ownership and coverage on a distinct set. Collapsing the records already breaks the preceding regularity and equal-ownership argument. It also does not show impossibility for every initial owner choice, every alternate construction, or the modified preprocessing in a different proof.

A minimal clarification would count paths by token before taking the endpoint image for B983–1020. Then a single token missing an edge at every level yields one distinct endpoint pair with the same property. The auxiliary fraction need never hold after deduplication or padding. This is a mathematical reading of the pinned text, independent of kernel verification.
