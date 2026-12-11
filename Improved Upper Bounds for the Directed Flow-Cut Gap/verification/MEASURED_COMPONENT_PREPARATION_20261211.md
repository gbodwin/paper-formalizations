# Measure the component restrictions and representative scan

The checked factor query retains exactly the prior optional integer on
every rational input. It now selects represented components by scanning
canonical weak labels in finite vertex order. Each reached label read
and equality check is measured. The component matrix uses charged
indexed adjacency and label reads, a checked binary label comparison,
and the measured address-table writer. Both retain the old vertex and
arc order and preserve zero-weight connectors.

The explicit recorded bound includes representative enumeration, the
restricted tables, the prior support and demand checks, and the optional
maxima. It is polynomial in the original vertex count and positive
stored rational width bound. This is a measured algorithmic model.
A complete addressed-machine time theorem still requires lower-level
bounds for inner structural storage and number operations.
