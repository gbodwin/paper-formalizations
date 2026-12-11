# Paid singleton closure check

The sampler retains the subunit residual check. When the residual reaches one,
it computes original threshold demands and checks their disconnection after
removing the maximal set of paid nonloop arcs. Payment uses the certified lower
factor for the original graph and its original total weight.

The check accepts exactly when a subset of the certified paid arcs is a valid
original-demand cut. On acceptance the returned literal mask encodes the full
paid set, consumes zero tape bits and satisfies the factor-two marginal bound
at the original universal factor. The source-length bound accounts for the
recorded parser, validation, mask assembly and writer charges.

The fixture covers acceptance with a disjoint dense residual clique of
modified mass three, refusal with an unpaid five-edge demand path, and parser
refusal on malformed input. A graph may require a non-singleton family or a
larger certified lower factor to admit more paid arcs. Full addressed-machine
bit time and a compact uniform family at the original factor on arbitrary
dense graphs remain open.
