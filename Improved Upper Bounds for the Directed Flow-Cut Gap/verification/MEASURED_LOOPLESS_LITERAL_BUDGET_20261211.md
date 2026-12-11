# Source-length bound for the literal off-diagonal certificate

The parser bounds the number of vertices and all fraction fields by the
literal source length. Lean uses monotonicity of the component budgets
to bound the recorded parser and certificate costs together by a
function of that length alone. The bound covers decoded acceptance,
decoded refusal and malformed input. The executable entry and sampling
behavior retain their prior definitions.

In the native checks, the accepted and refused decoded sources use
22,898 and 33,239 combined units. Malformed input uses 23 parser units.
All three fit the same source-length envelope. The bound covers the
recorded operations in this certificate. General exact factor search
and full addressed-machine bit time remain separate obligations.
