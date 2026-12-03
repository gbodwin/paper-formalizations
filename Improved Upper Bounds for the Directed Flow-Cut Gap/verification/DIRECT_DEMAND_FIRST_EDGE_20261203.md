# Direct-demand-first edge solver

`DirectDemandFirstEdge.run` reads the original edge input. When the addressed
shortcut finds the least feasible cut, it emits that cut and the full unread
tape without invoking the fallback. Otherwise it invokes the binary-plan
solver on the original source and tape. The other edge entry points keep
their existing answers.

- `run_value`, `accepted`, and `declined` identify the complete optional
  binary output in each branch. The exact shortcut returns a minimum cut for
  any nonnegative price vector by `DirectDemandCut.select_optimal`.
- `complete` proves that a successfully parsed input with the original tape
  budget produces a valid decoded result. The unused tape is the original
  suffix after the number of bits consumed. The shortcut consumes zero bits.
- `fairTape` identifies the law as a point mass on an accepted shortcut and
  as the original paired law on fallback. For feasible inputs,
  `probability_le` shows that exceeding any price threshold is no more likely
  than with the original paired solver. Consequently `approximation_uniform`
  retains its uniform two-scale probability bound.
- `run_paid` bounds the composed recorded charge by a polynomial in source
  length and numerical confidence. `accepted_paid` gives the source-length
  bound when the shortcut returns. This composes the two recorded ledgers.
  Complete structural addressed-machine bit time remains open.

The executable checks cover a positive-price direct cut, malformed input, and
a zero-price detour whose direct mask fails and triggers the binary-plan
fallback. The fallback fixture checks its decoded cut, four unread bits, and
the exact sum of the charges of the reached branches.
