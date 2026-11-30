# Direct generation of degree-ordered edge supports

The exact rational-budget evaluator builds each loopless graph one source row at a time. The targets exclude the source. `List.sublistsLen` selects precisely the targets of the chosen outdegree, and that degree becomes the minimum for the next row. The executable builds the list of retained supports before evaluating them.

`EdgeFactorOrderedGeneration.edgeLists_complete` proves that every loopless graph with nondecreasing outdegrees has its complete edge support in the generated list. `RationalUniversalEdgeFactor.compute_compiler_eq` preserves the exact result for all real lengths and prices at the rational budget. The general branch remains exhaustive up to the proved ceiling. The native comparison checks the complete filtered reference sets for zero, two, three, and four vertices.
