# Capped weight test on retained demand paths

Let the input have at least two vertices. Take W to be its original total
weight, a to be the exact edge factor at W, and m to be a positive integer
horizon multiplier. Pay for arcs of weight at least 1/(40*a), in the branch
where W is at least one. In the remaining graph keep the arcs on paths for
the original threshold demands. Apply the capped weight test to the
reweighting of this retained graph at precision a*m, still with budget W.

If the retained reweighted total U exceeds W, assume its capped shares
min(1, 2*a*q_e) are at most b and the retained sum of q_e times these
shares is at least U - W + b/(2*a). The theorem takes b nonnegative and
requires its share bound on all retained arcs. Below unit total, the empty
cut suffices. At or above unit total, lift the uniform family by adding
the paid arcs to each cut.

Every slot cuts the original threshold demands and the marginals are at
most 40*a*w_e. The horizon uses that same original budget and the chosen
multiplier, including multiplier one where the assumptions hold.
