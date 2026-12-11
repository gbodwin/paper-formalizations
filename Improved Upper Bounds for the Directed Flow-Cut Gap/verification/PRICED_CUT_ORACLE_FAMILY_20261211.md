# Priced-cut oracle for original-weight families

`RationalOriginalEdgeFamily.buildUsing_spec` and `lawUsing_spec` apply to any
oracle whose returned cut separates the original threshold demands, avoids the
designated light arcs, and costs at most `2α` times the raised-weight price
objective. The original factor `α` and scale `k` must be positive, and `α`
times the original light mass must be at most one quarter. The construction
retains the fixed horizon at `k` and gives every original arc marginal at most
`8α` times its original weight. The canonical procedure still uses the
previous exact finite search. The proof of its guarantee shares the general
oracle proof.

`PricedOracleFamily.history_value` equates the stored binary execution to the
logical history for the same oracle, including the complete ordered cut list.
`history_spec_and_paid` combines the original marginal proof with the recorded
bound. If the stored quantities satisfy the stated width bounds and the oracle
charges at most `cap` on price rows of the proved reached width, the ledger is
at most the existing raised-price arithmetic budget plus `horizon * cap`.
This states the oracle assumption in Theorem 33’s construction separately
from the measured price updates. General efficient exact-factor computation,
complete addressed-machine bit time, and the unrestricted original-factor
vertex-near-linear horizon remain open.

The executable chain fixture chooses the cheapest arc with two opposite tie
orders. Both produce distinct valid lists with 241 cuts and pass the original
marginal check. Both stored runs reproduce their full ordered list and each
accumulates 1,928 synthetic units across the two oracle counters. Those units
exercise counter composition.
