# Measured preparation for the unit-budget edge sampler

`BinaryUnitBudgetQuota` computes each singleton quota with the original binary
numerator and denominator. Binary multiplication and long division give
`floor(2n·w(e))`, including padded inputs. The charge is bounded in terms of
the field widths. The ordered scan charges each computed quota and each
emitted copy. On the positive-dimension, weight-one branch with a rejected
empty cut, it returns the same list of at most `2n` cuts.

`MeasuredUnitBudgetPreparation` sums the actual arc weights in binary and
checks the sum against one. It tests the original threshold demands against
zero lengths on the same adjacency. An original threshold demand passes that
test exactly when it is already unreachable. The empty-cut decision therefore
agrees with the original criterion and uses the charged shortest-path
routine. The other branch computes the binary quotas in the original order.

`MeasuredUnitBudgetWire.draw_spec` preserves the complete optional draw and
unread fair tape for every literal source and tape. A successful frame has
positive dimension, original total one, and an empty explicit-demand field.
The prior cut validity, bounded rejection law and deletion marginals transfer
through pointwise equality under their original hypotheses. The outer numeric
field measures deterministic parsing and preparation, including the weight
test, charged reachability checks and reached quota output. The bound uses the
decoded vertex count and source length, and the parser proves that the count
is at most the source length. The inner draw uses the checked fair-bit
sampler with its own returned charge. Malformed frames and explicit demands
retain only the recorded parsing fee and rejection allowance. The complete
addressed-machine bit-time proof and the general exact-factor runtime remain
separate obligations.

The scalar fixture uses a padded 93-bit dimension with a padded fraction and
checks the binary quota independently of list materialization. Its chain
fixture checks the exact order of the five emitted cuts.
[Binary quota fixture](MeasuredUnitBudgetFamilySmoke.lean)

The original-frame fixture checks the active chain and a dense no-demand
graph, selected cuts and literal suffixes, and deterministic preparation
charges. It also checks short tape, malformed and explicit-demand frames,
and a non-unit total. [Original-frame fixture](MeasuredUnitBudgetWireSmoke.lean)
