# Polynomial-time scope after Theorem 3.7

## Approved clarification

The randomized polynomial-time guarantee for the ordinary expander decomposition refers to Theorem 3.5. Theorem 3.7 gives the cited existence result for length-constrained expander decompositions under arbitrary vertex weights. For the uniform weights and active parameters of the corrected Section 5 construction, we compute the required edge deletion deterministically in polynomial time. We make no claim here of a polynomial-time algorithm for physical deletion over the full parameter range of Theorem 3.7.

## Consequences for the construction

The physical split precedes all random choices. On the current graph, the algorithm builds a cover of the distance-at-most-h relation and tests a deterministic collection of grid connections. A failed test pays for deleted edges through a decrease in a distance potential. The graph strictly shrinks, so at most |E|+1 attempts suffice. A successful test certifies expansion of the physical residual for every h-local integral demand whose incoming and outgoing loads at each vertex are both at most W, using integer moving-cut tolls. The construction retains the paid edges separately and coordinates routes across overlapping clusters.

For the active parameter u, the split uses h=Du, slack u^20 and a uniform integer weight W=floor(f N^(1/(2u))). Its deletion bound h N W N^(1/u²) meets the required price at φ=1/log N. Reciprocal expansion is O_D(log^17 N). This approved O(t) radius uses D=32 for the box’s overlap choice and D=16 for the prose choice. The box originally used h=3t. The active parameter may be smaller than t. The finite price and stretch transfer are in the original requested parameter t.

For unweighted simple graphs and positive integers N, f and k=t, the corrected randomized construction gives the Theorem 1.13 guarantee of k^O(k) stretch and Õ(f N^(1+1/k)) edges. Theorem 1.14 remains conditional on the stated improvement to the rigidity bound of Theorem 1.12. Under that hypothesis the same algorithm with a different parameter choice gives O(ℓ·poly(s)) stretch and Õ(f N^(1+O(1/s))) edges. The finite comparison, including the specialization of the rigidity hypothesis and uniformity of the coefficient, is detailed in the companion. Both output guarantees have failure probability at most 2/N³. This probability concerns the randomized sparsification stage. The split is deterministic.

## Evidence and scope

The pinned source is [arXiv:2309.06696v1, PDF page 15](https://arxiv.org/pdf/2309.06696v1#page=15). The clarification preserves the literal reference to 3.5 and the general existence statement in 3.7. It records the approved scope in the companion without changing the manuscript. The citations are LS21 for 3.5 and HRG22 and HHG22 for 3.7. The sentence after 3.7 names 3.5 and cites HRG22, HHG22 and HHT23a.

Pure56.decompose, Pure56.theorem13 and Pure56.theorem14 prove the finite guarantees in Lean. Pure56.polynomial and Pure56.fullBudget bound specified probes and random-bit counts. The polynomial-time conclusion also uses the written analysis of table sizes, arithmetic widths, cover construction and simulation of a single random history. The all-demand route choices used to prove expansion are absent from the executable split. No enumeration of the probability space or general decomposition oracle is needed.
