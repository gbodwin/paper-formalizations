# Uniform edge cuts with bounded positive overlap

Use the original total weight \(W\) and exact factor \(\alpha=\mathrm{efg}(n,W)\). Every original simple threshold-demand path must lie in some block, and each block must satisfy the existing small-mass hypothesis. Bounding each block by \(k\) positive actual arcs is sufficient. Zero-weight arcs and unused pairs can appear in any number of blocks.

Suppose each positive actual arc lies in at most \(b\) blocks. Lean proves the same indexed list length \(\lceil2k \log(4\alpha kW+n^2)\rceil+1\), with all listed cuts valid and inclusion probability at most \(8b\alpha w(e)\) for every arc \(e\). An index at which the joined cut hits an arc belongs to the union of the hit sets from blocks containing that actual arc. The sum of the per-block counts bounds this union. Zero-weight arcs have zero marginal in each block.

The earlier disjoint-positive result is the case \(b=1\), with its original statement preserved. Taking \(k=n\) yields the vertex-count horizon when the hypothesis holds. The unrestricted dense original-factor horizon remains open.
