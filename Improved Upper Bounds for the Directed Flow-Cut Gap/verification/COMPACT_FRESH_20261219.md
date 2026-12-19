# Generating the fair tape one bit at a time

[The binary request](COMPACT_BINARY_20261219.md) gives a length word.
The new entries `CompactFreshBits.vertex` and `CompactFreshBits.edge`
accept a monadic bit action, a source bit list and a confidence bit
list. The caller no longer has to build the random tape. Each entry
runs the binary request once. The [word loop](../DirectedFlowCutGap/BinaryRandomWord.lean)
tests the binary counter, decrements it, asks for one bit and continues.
It returns the bits in request order. Its proofs cover zero requests
and redundant high zeroes.

## Distribution, validity and price

The probability statements use an ideal independent fair bit for each
request. In this model `CompactFairWord.law` proves that the whole list,
including its order, has exactly the distribution used in the solver
proof. The theorem does not assert fairness of an arbitrary bit source.

The returned report contains the generated tape, the optional frame
and a work counter. For every parsed instance and every report in the
support, `CompactFreshGuarantee.valid` gives a valid result. Its suffix
is the exact unused part of the generated tape. Infeasibility certifies
that no fractional solution exists. The validity predicate does not
certify the endpoint annotations independently.

For a feasible input, `CompactFreshGuarantee.paired` bounds the chance
of any failure on this report by max(1,n) raised to −κ. This includes a
missing or malformed frame, an invalid integral cut, selection of any
nonedge, a suffix mismatch or a price exceeding

    C min(n^ε √W, n^(1/3+ε)) · fractional cost

for even one feasible comparator. Here ε is positive. One positive C
works for both models, with separate probability bounds. W and the
fractional cost come from the comparator being tested. The universal
quantifier is a property proved about the answer. The algorithm never
enumerates all fractional cuts.

## Recorded work

`CompactFreshBudget.paired` gives one polynomial bound for every report
in the support on a parsed input. The argument is the graph bit length
plus the confidence word length plus its numerical value κ. Reported
work sums the binary length request, the counter loop, the copied solver
and eight bookkeeping units. The word loop includes zero tests, binary
predecessors, requests and list construction. The earlier allowance for
supplied bits is used only to obtain an upper bound. It is absent from
the actual work counter.

The common polynomial is large. Even a small graph can request an
impractically long tape. This result concerns recorded work under a
fair-bit primitive. It leaves physical allocation, internal references,
complete machine bit time and any implementation of a physical random
source outside its scope. The report retains the tape by reference.
Serializing the entire report is outside this cost.

## Reproduce

```bash
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.CompactFreshGuarantee
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/CompactFreshAudit.lean"
lake env leanchecker -v DirectedFlowCutGap.CompactFairWord DirectedFlowCutGap.CompactFreshBits DirectedFlowCutGap.CompactFreshBudget DirectedFlowCutGap.CompactFreshGuarantee
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/CompactFreshSmoke.lean"
```

The interpreter exercises the counter loop with deterministic state
and a zero-length wrapper with a mock solver. These tests check the
number and order of calls and the recorded bound. They do not test the
distribution of any real random source or run graph optimization.
