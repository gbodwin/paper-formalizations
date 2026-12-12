# Finite tape budget and rejection bound

For a computed least-factor certificate, let the number of actual arcs be M and let the stored rational mass numerators and denominators fit in B bits. Lean bounds the required literal fair tape for T attempts by ((M+1)B+1)T bits. The same proof uses the actual certificate support size when it is smaller.

On a sufficient uniform tape, Lean proves the probability of returning a valid original-demand cut is at least one minus 2 to the negative T. This combines the positive ticket count of an accepted normalized witness with the bounded-rejection law. The bound includes the zero-trial case and does not change which cuts are returned or their marginal cap.

These statements bound random bits and finite rejection. General exact certificate generation remains exhaustive and full addressed-machine bit time remains open. The native fixture uses three one-bit attempts for the unit edge and verifies seven successful cut outcomes and one failure over the eight tapes.
