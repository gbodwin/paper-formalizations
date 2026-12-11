# Addressed solver width clamp

`MachineNaturalMaximum` reads two self-delimited binary words, computes
their maximum on the reached addressed heap, emits the selected word and
returns the literal source suffix. It keeps the selected padding and uses
the right operand on ties. Lean bounds the complete execution, including
input and output, by a polynomial in the operand widths.

`MachineSolverClampedControls` uses the fixed maximum to clamp the
computed dimension width to at least one. The verified vertex and edge
setup values for the draw bound, amplification exponent and confidence
count remain exact. The recorded work is the earlier fee plus the reached
clamp fee and has a polynomial bound in the input bit widths.

`MachineClampedSourceControls` combines the charged original parsers with
this setup and retains the decoded input. It pays only for parsing on a
malformed frame. The bound on charged setup and parsing together is
polynomial in source length plus numerical confidence. The frame entry
stops after setup. Integrating that entry through the outer rounding
callbacks and proving their complete addressed bit time remain open.

The native fixtures check literal padding, ties and suffixes, the zero
and positive setup dimensions, and original vertex and edge frames.
