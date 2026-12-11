# Uniform edge families from the exact marginal law

Let W be the original edge-weight total and m the number of positive
nonloop arcs. Write α = efg(n, W) for the universal factor.
`ShortUniformMarginal.edge_uniform_at_original_positive_nonloop_count`
gives a nonempty list of at most m + 1 cuts. Each cut meets every original
threshold demand. The frequency of an edge e is at most 2αw(e). Drawing a
list slot uniformly gives that marginal law.

Zero-weight arcs have zero probability of appearing in the original law.
A self-loop cannot meet an original simple path. After projecting away
those coordinates, Carathéodory's theorem supplies at most m + 1
indicators with the exact same weighted mean. For s indicators with
normalized weights pᵢ, allocate ⌊2s pᵢ⌋ copies of each cut. At least s
slots are available. Taking exactly s slots yields the claimed frequency
bound.

This improves the previous positive-arc horizon by removing the logarithmic
factor in the arc count. Unrestricted dense graphs can have quadratically
many positive nonloop arcs. The proof is an existence result. It provides no
general constructive bound for finding the mixture or realizing the cuts on
an addressed machine.
