# Automatic weak-component labels for the original graph

A single measured closure of the symmetric adjacency matrix identifies the
weak components of the actual directed graph. Each vertex receives the
first reached vertex in the fixed vertex order. Lean proves that two labels
agree exactly when their vertices lie in the same weak component. An actual
arc of weight zero still connects its endpoints for this purpose.

`AutomaticMeteredLabels.draw_spec` reads the existing original graph
bitstring and derives the label vector before entering the measured checked
sampler. It preserves the complete typed optional result, recorded sampler
fee, consumed count and unread suffix. The recorded bound includes graph
parsing, symmetric adjacency layout, closure, reached label reads and the
checked draw. The existing below-unit or surplus budget check still applies
to each component. That check uses the earlier fixed ceiling.

The fixture constructs labels `0,0,0,3,3,5` from an original six-vertex
bitstring. It includes a zero-weight arc and an isolated vertex. The selected
cut meets the original demand and preserves unread bits `1010`. Full
addressed-machine bit time, general exact-factor computation and an original-
factor vertex-near-linear family for unrestricted dense inputs remain open.
