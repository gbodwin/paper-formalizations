# Parse a literal graph and check the optimized guard

The wire reads the existing charged graph frame and derives a common
stored width from the source, factor word and multiplier word. Lean
proves that its Boolean answer agrees with the rational optimized
guard on the exact decoded fields. A malformed frame returns no
decision. A refused valid graph returns a negative decision.

The recorded-work bound includes parsing and checking the graph.
On acceptance with the exact original factor, the two existing
rational constructors return the same verified cut list. That
agreement uses the existing constructor, with factor evaluation,
cut synthesis and addressed-machine realization separate.
