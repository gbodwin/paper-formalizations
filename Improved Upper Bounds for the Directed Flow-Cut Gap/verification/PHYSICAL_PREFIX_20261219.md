# Addressed input and physical storage for retries

[Two addressed words](PREFIX_STATE_20261219.md) specifies the counter and
prefix as entries of a finite store. The present implementation uses the
addressed graph reader and executes a fixed program on a fresh heap at each
probe. It makes no assumption that the counter or the prefix fits a host
machine word.

## Where the work is charged

1. [The preliminary read](../DirectedFlowCutGap/PrefixAddressedParser.lean)
   uses the compact addressed parser. A malformed source is rejected before
   the tape request. Its refusal cost can be higher than the earlier parser's.
2. [The write program](../DirectedFlowCutGap/PhysicalPrefixWrite.lean)
   starts from an empty trie, requests two slots and writes the counter at
   key 0 and the prefix at key 1. The 244-instruction program runs for at
   most 3,434 successful steps. The input packer has already placed both
   payloads in the initial heap. The proof charges this variable-size
   packing separately, and also accounts for termination.
3. [The readback](../DirectedFlowCutGap/PhysicalPrefixRead.lean) executes
   the second query on the state reached by the first. Neither missing
   entries nor any fallback result can occur in a transfer. For combined
   width n the heap just after the writes contains at most 7(n+3)+9+3434
   cells. The two queries append at most one and three cells respectively.
   The modeled charge for the transfer is at most a cubic polynomial in n.
4. [The loop](../DirectedFlowCutGap/PhysicalPrefixLoop.lean) passes the
   recovered words to the probe, decrement and prefix extension. Projecting
   out its storage bill preserves the report in every lawful monad.
   [The transfer bound](../DirectedFlowCutGap/PhysicalPrefixBill.lean)
   counts every attempt including exhaustion for any bit distribution.
5. [Both graph entries](../DirectedFlowCutGap/PhysicalPrefixChecked.lean)
   admit one polynomial in source length plus confidence width plus
   numerical confidence. It bounds reported work plus storage on every
   outcome of the ideal fair source. [The guarantee](../DirectedFlowCutGap/PhysicalPrefixGuarantee.lean)
   preserves first successful prefix, validity and simultaneous price
   through equality of the joint tape and frame law. Price requires a
   feasible fractional cut. Infeasibility annotations remain opaque.

The two words cross a fresh heap on every attempt. Host-level control still
composes the packer, runs, queries and retries. These results leave open
full machine bit time for the inner solver, allocation and reclamation,
and implementation of the random source. The control heap size does not
bound total solver storage.

## Reproduction

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.PhysicalPrefixGuarantee
for name in PrefixAddressedAudit PhysicalPrefixAudit; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/$name.lean"
done
for name in PrefixAddressedSmoke PhysicalPrefixSmoke PhysicalPrefixGraphSmoke; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/$name.lean"
done
```

The six literal roundtrips preserve empty words and high zero bits. Six
more tests compare a mock probe against the list loop at zero through three
draws, including success at the cap and exhaustion. Each graph fixture uses
four malformed sources, two empty instances and one demanded zero-price
edge. All seven consume zero bits.
