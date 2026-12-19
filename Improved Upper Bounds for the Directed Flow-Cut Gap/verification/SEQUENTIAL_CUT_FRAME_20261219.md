# Reading cut masks from sequential storage

A vertex cut is stored as a list of bits. An edge cut is stored as a
list of references to bit lists. The dimension is an untrusted binary
word, low bit first. The reader accepts exactly the declared length
for a vertex mask and exactly a square of that side length for an edge
mask. Empty shapes are valid at dimension zero.

Each read traverses the list using a binary index. An initial lookup
just beyond the declared end detects extra cells. If the count is too
large, the prefix scan stops on its first missing cell. It never needs
to allocate the claimed number of cells. This matters when a short
binary word describes a number far larger than the stored data.

`SequentialCutFrame.both` controls the recorded work of reading,
validating and writing a cut frame with a common polynomial in the
stored bits, row references and dimension width. It applies even to
malformed storage. The writer receives the decoded dimension only on
success. It normalizes the dimension, accepts the guarded successful
halt and keeps the unread suffix. `SequentialCutFrame.decoded` proves
that either model's stored mask decodes to the corresponding typed cut
and the exact suffix. It permits redundant high zero bits.

The starting representation is supplied list storage. The proof does
not account for extracting this storage from solver arrays, allocating
physical records or the bit cost of every host operation. The packed
solvers still use the indexed typed formatter. This is an alternative
checked path for cut outcomes. Infeasibility witnesses and invalid
outcomes use the existing formatter.

## A separate sampler cost calculation

`StreamGraphBudget.draw_charge` brackets the stream sampler's recorded
work between the graph search charge plus one and the search charge
plus a fixed polynomial in the source bit length. This holds on every
tape, including failed calls. For any chosen input class,
`StreamGraphBudget.polynomial_iff` gives the equivalence of polynomial
recorded charges for the sampler and for its search. It leaves the
general search bound open.

## Local checks

Run from the repository root with the pinned toolchain and dependencies.

```bash
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.SequentialCutFrame +DirectedFlowCutGap.StreamGraphBudget
lake env lean -DautoImplicit=false -DwarningAsError=true "$paper/verification/SequentialMaskAudit.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$paper/verification/StreamGraphBudgetAudit.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/SequentialMaskSmoke.lean"
lake env leanchecker -v DirectedFlowCutGap.SequentialResultScan DirectedFlowCutGap.SequentialMaskRead DirectedFlowCutGap.SequentialMaskBridge DirectedFlowCutGap.SequentialCutFrame DirectedFlowCutGap.StreamGraphBudget
```

The smoke test exercises the reader and the frame rejection path.
The successful addressed writer is covered here by the proof.
