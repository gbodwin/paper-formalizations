# Compact output and simultaneous price comparison

`CompactOutputValidity.paired` combines the two
validity statements, a bound on the sum of the solvers' recorded work
and one approximation constant for both models.

For a successfully parsed instance and any tape of at least the model's
specified budget, the returned frame decodes to a valid outcome and the
exact remaining tape. Valid outcomes depend on feasibility. An infeasibility
result proves the absence of a feasible fractional cut. The validity
predicate does not separately certify the reported endpoints. The edge
model can omit them. Failed parsing is outside this totality statement.

For a parsed, feasible input, `CompactFairCut.paired` states the failure
bound directly on the uniform random tape. Success requires an actual
cut frame, decoding with the exact unused tape, a valid integral cut and
the cost inequalities below. The selected edges must be graph edges.
A missing frame counts as a failure. The proof uses the exact length of
tapes in the support of the uniform distribution.

## One draw and all feasible comparators

Fix ε positive. There is a single positive constant C for the vertex
and edge models. In either model take the uniform tape of its prescribed
length at confidence κ for a parsed input. Except with probability at
most max(1,n) raised to −κ, the returned price satisfies

    price ≤ C min(n^ε √W, n^(1/3+ε)) · fractional cost

for every feasible fractional comparator on that same draw. Each
comparator contributes its own total weight W and fractional cost.
The two models can have different input types and tape lengths. The
theorem gives each model its own probability bound. It makes no claim
about the intersection of success events for two different runs.

Here is why the quantifiers can be exchanged. Consider all outputs that
exceed at least one comparator's price threshold. If this set is empty,
the failure probability is zero. Otherwise choose a least-price member
of it. A comparator witnessing failure on that member also witnesses
failure at every higher price. The existing probability bound for this
one comparator suffices. Finiteness is required only of the possible
solver outputs. The comparator set can be infinite. Increasing each of
the two constants to their maximum only shrinks the corresponding event.
See `SimultaneousPrice.uniform` and `CompactPriceLaw.simultaneous`.

## Execution and scope

The compact writer starts the 57-instruction table at 30 on a fresh
compact heap. It accepts only halt 44 and rejects an empty family at 34.
It charges startup, the instruction trace including the terminal attempt,
event handling, conversion of typed data and framing. The packed solver
retains the full lookup-table reservation and the same optional bytes
and literal suffix as `FetchPaidFrame`. The polynomial is in source bit
length plus the numerical value of κ. This is a recorded-work theorem.
A complete bit-time bound for all host storage and outer operations
remains open. The sequential list reader is a separate path.

The native tests cover the output stage. `CompactCutSmoke` checks the
empty-family rejection, a tag-only edge result, a vertex cut and an edge
cut. `CompactTypedSmoke` exercises all tags and all 16 two-vertex edge
masks on each of two suffixes. It compares the full frame with the
reference codec and checks the decoder's dimension and remaining tape.
Neither fixture runs the preceding graph optimization.

## Reproduction

Run from the repository root with the pinned Lean toolchain.

```bash
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.CompactFairCut
for name in CompactCutAudit CompactPaidAudit CompactPriceAudit CompactValidityAudit CompactFairCutAudit
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$paper/verification/$name.lean"
done
lake env leanchecker -v DirectedFlowCutGap.CompactCutWriter DirectedFlowCutGap.CompactTypedFrame DirectedFlowCutGap.CompactPaidFrame DirectedFlowCutGap.SimultaneousPrice DirectedFlowCutGap.CompactPriceLaw DirectedFlowCutGap.CompactOutputValidity DirectedFlowCutGap.CompactFairCut
```

The native programs require compiling and linking the Lean-generated C
with the project dependencies. Their reported operation counts are
charges in the formal model. They are independent of wall-clock time.
