# Streaming the demand subsets

`EdgeFactorOrderedGeneration.foldSublistsUntil` visits each sublist of a list in the reference `List.sublists'` order. It checks the stop condition before opening a branch. Lean proves equality with the reference fold for any accumulator and consumer.

The compiled rational factor evaluator uses this traversal on the list of reachable demand pairs for each graph support. Both subset orders have the same members. The upper bound for each region candidate implies that either order returns the same maximum, including when the search stops at the universal ceiling. The exact integer factor still applies to real lengths and prices at nonnegative rational budgets. Region evaluation and the general worst case remain exhaustive.

The executable fixture compares all 128 subsets of seven demands to the ordered reference and checks a consumer that stops at the first sublist of 200 demands.
