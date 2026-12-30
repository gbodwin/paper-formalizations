# Feasibility of the optimization problems

**Approved conventions.** The verified facts below explain the corrections. These qualifications leave all the lower-bound witnesses, theorem bounds and parameter ranges intact.

## 1. Vertex multicut, §5.2 and footnote 16

[V4 PDF p. 42](https://arxiv.org/pdf/2212.11944v4#page=42), L3185–3206 and L3261–3262. The source only permits deleting nonterminals. Footnote 16 says “We assume the input is such that no demand pair (s, t) has an edge going directly from s to t, so that the cut exists.”

This is false. Consider the demands (0,2) and (1,4), with the following graph.

```
  0 ───→ 1 ───→ 2
          │
          ↓
          3 ───→ 4
```

The four terminals are 0, 1, 2, 4. Both demands are reachable and neither is an edge. Only 3 is deletable, so 0 → 1 → 2 survives every permissible cut. [VertexTerminals.footnote16](Proofs/VertexTerminals.lean) checks the graph and the impossibility of a cut. The exact characterization in the same module follows by deleting all nonterminals.

**Approved replacement for the last sentence of footnote 16.** “We assume that no demand pair is joined by a directed path consisting entirely of terminals, so that a cut exists.” In the vertex-cut LP at L3193–3199 take V to be the nonterminal set, or equivalently fix all terminal variables to zero. The constraint for a terminal-only path would otherwise be interpreted incorrectly.

**Impact.** This makes the feasible domain of the vertex-cut ratio in the cited L53 explicit. The corrected private-source and private-sink construction already sends every demand through nonterminals, including the one-layer case. The direct edge proofs of T5, T52 and T64 do not use the invalid inference.

## 2. Approximate distances, D21, L50 and T51

[V4 PDF p. 40](https://arxiv.org/pdf/2212.11944v4#page=40), L3070–3076 and L3109. D21 says a directed weighted graph, without stating a sign convention. If signed weights are admitted, take the sole edge s → t of weight −1 and demand (s,t). At stretch two the full graph has distance −1 > −2. Every subgraph fares at least as badly. The distance is attained, so existence of minima alone does not resolve this case.

**Approved clarification.** “Assume that each reachable demanded distance is finite and attained, and is nonnegative if α > 1.” Equivalently use feasible instances with attained distances. This admits negative edges and, at α = 1, signed finite minima. Unreachable demands impose no condition. For L50 the expression 2pk/T must already lie in D21's stated domain α ≥ 1, with n ≥ 2 and 1 ≤ p ≤ n² for the multiplicative comparison.

[FeasibleInputs.possible and singleArc](Proofs/FeasibleInputs.lean) prove the exact test for attained distances and the example over a linearly ordered field. Any subgraph minimum is at least the graph minimum. If the test holds, the whole graph is feasible. The predicate in Lean quantifies over attained minima, so its use as the source definition requires the stated attainment convention. This is distinct from D19–20. L50 and T51 only use positive integral witnesses and remain valid on every domain containing them. D12, D15 and D20 require no new restriction on signs.

## 3. Edge multicut, sparsest cut and DSF

Use the following feasible domains. The discussion of positive gaps concerns lower bounds only.

* [D13](https://arxiv.org/pdf/2212.11944v4#page=9), L483–484, and [D22](https://arxiv.org/pdf/2212.11944v4#page=41), L3168–3170, say every demand set. Require s ≠ t for every edge-multicut demand. A diagonal demand survives deletion of all edges via the empty path. Deleting all edges separates every off-diagonal pair.
* [D23](https://arxiv.org/pdf/2212.11944v4#page=47), L3653–3668 and L3733–3735, divides by the number separated. Use nonempty off-diagonal demand sets and minimize only over cuts separating at least one pair. Empty and purely diagonal demand sets cannot produce a positive denominator. Diagonal demands in a mixed set can be discarded since they never contribute to the number separated.
* [D24 and D25](https://arxiv.org/pdf/2212.11944v4#page=48), L3785–3787 and L3800–3817. Require reachable demand pairs when using finite DSF or vertex-DSF optima. An unreachable demand in the edgeless two-vertex graph makes both the purchase and unit-flow problems infeasible. A ratio such as that in Claim 66 requires a positive denominator.

[FeasibleInputs.multicut, sparse and steiner](Proofs/FeasibleInputs.lean) prove the exact tests. The lower bounds T5/52/64 and T6/65 use reachable, off-diagonal instances, positive denominators and feasible flows. The inequalities with a universal comparison factor make sense directly on the instances in the proofs. [ApprovedInputs](Proofs/ApprovedInputs.lean) checks that the product demands are nonempty, reachable and off-diagonal. A terminal-only walk has zero toll, contradicting the positive toll on every product route. The vertex weights vanish on terminals. Each Steiner certificate with positive denominator has an actual simple route for each demand.
