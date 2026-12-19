# Two addressed words between retries

The [demand-driven solver](COMPACT_PREFIX_20261219.md) keeps a binary
counter and an ordered list of random bits. The
[stored version](../DirectedFlowCutGap/PrefixStateLoop.lean) passes them
to the next retry through the existing binary payload store. At each
attempt it reserves two slots, writes the counter at address 0 and
the tape at address 1, and reads both words back before probing.
The store is fresh for each attempt. Its extent is always two words.
The sizes of those words vary.

## Semantics and cost

* [Storage](../DirectedFlowCutGap/PrefixStateStore.lean) proves that
  both writes succeed, the keys are in range and reading recovers the
  two words. The work includes reservation, bit copies and binary
  address comparisons.
* [Report preservation](../DirectedFlowCutGap/PrefixStateRefinement.lean)
  holds for any lawful monad. The projected output agrees with the
  earlier solver in that same monad. In particular both executions
  use the same sequence of random requests in a stateful replay.
* [The storage bound](../DirectedFlowCutGap/PrefixStateBill.lean)
  counts the first attempt, each retry and any final failed probe at
  the cap. The bound works for an arbitrary distribution of bits.
* [The graph entries](../DirectedFlowCutGap/PrefixStateChecked.lean)
  retain the preliminary parser. The theorem `paired` projects away
  only the added storage counter. It preserves the earlier tape, frame
  and work together. With the independent fair-bit primitive the earlier
  validity and price theorems therefore apply to the projected report.
  The theorem `all_inputs` bounds the sum of reported work and storage
  by a polynomial in source length, confidence width and numerical κ.

These results cover the two variable-length control words. They leave
physical allocation and reclamation, the random provider and remaining
inner solver operations outside a full machine bit-time proof. Earlier
stored states need not remain accessible. The proof makes no bound of
two words for the rest of the solver.

## Reproduction

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.PrefixStateChecked
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/PrefixStateAudit.lean"
for name in PrefixStateSmoke PrefixStateExamples; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/$name.lean"
done
```

The examples use a mock probe that succeeds exactly when the prefix
reaches a chosen length. The bit action repeats 010. Each row gives
the cap, threshold, number of draws, tape, frame (a dash means none),
original work and additional storage charge. The mock probe costs
seven plus the prefix length and the loop starts with twelve units.
The 90 rows illustrate the control rule. They make no measurement
of graph optimization speed.
