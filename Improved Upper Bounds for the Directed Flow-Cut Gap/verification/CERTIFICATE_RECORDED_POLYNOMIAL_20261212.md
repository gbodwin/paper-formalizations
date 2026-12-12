# One polynomial for supplied-certificate verification fees

Lean now bounds the sum of the recorded framing, assembly and checker fees by evaluation of one explicit polynomial in the combined graph and certificate bit lengths, plus one. The theorem applies to arbitrary input bit lists, including a malformed graph, a malformed certificate, a well-formed semantic refusal, and acceptance.

This follows by bounding the decoded graph dimension and support count by their supplied lengths, using the source-derived scalar widths and refutation node count, and comparing the recorded budget formulas to the polynomial. The existing executable operations and fee definitions are unchanged. The polynomial bounds the stated recorded costs. Complete addressed-machine time, remaining set and host operations, and general efficient certificate generation are separate obligations.
