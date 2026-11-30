# Original-factor edge families using replacement walks

For a directed subgraph on the same vertices, supply a replacement walk for every original arc. Require each walk to have length at most its original arc length times a common stretch. Lean lifts a chosen subgraph cut by selecting each actual original arc whose replacement walk meets that cut. A surviving original walk would concatenate surviving replacements, so the lifted cut separates every original threshold pair.

`ExactFlowCutGap.edge_uniform_of_short_replacements` uses the number of positive-weight subgraph arcs to set the horizon. If at most (k) such arcs remain, the horizon is at most `smallMassHorizon n k W α`, with `W` the original total and `α = efg(n,W)`. The marginal is at most (8α) times the stretch times the original arc length. Taking (k=n) yields a vertex-near-linear family with this stretch loss. Stretch one gives the original-factor bound when each replacement walk is no longer than its original arc.

The theorem assumes the subgraph and replacement walks. It leaves the construction of such a subgraph on unrestricted dense directed graphs and efficient general exact-factor cut search open.
