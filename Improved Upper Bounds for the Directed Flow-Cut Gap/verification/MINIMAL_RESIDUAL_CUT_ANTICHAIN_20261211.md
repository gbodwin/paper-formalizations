# Bound the retained component cuts by Sperner's theorem

For a component with `r` available positive residual arc coordinates,
different ordered sublists give different finite cut sets. The
inclusion-minimal admissible cuts therefore form an antichain on the
`r`-element ground set. Lean bounds the number of retained cuts by
`Nat.choose r (r / 2)`, including the empty-coordinate case.

The same binomial replaces the candidate count in the existing bound on
the trie's measured key work. The measured optimizer, complete cut list,
and reached pruning charge have the same definitions. The bound covers
the filtered trie key work. The powerset candidate generation and the
proper-subset filter keep their separate work bounds.
