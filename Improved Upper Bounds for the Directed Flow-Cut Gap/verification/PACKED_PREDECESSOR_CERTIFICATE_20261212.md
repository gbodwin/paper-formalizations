# Packed predecessor certificate verification

The supplied-certificate verifier maintains the required and allowed predecessor edges as Boolean adjacency masks. It records ordered price and graph scans, membership reads and reached insertions and erasures. Impossible leaves check the current allowed mask directly. An excluded branch is reached only after the included branch succeeds. The lower verifier is skipped on zero factor or after an upper refusal.

Relative to direct upper-mask verification, Lean proves the same factor, acceptance decision and unread suffix, the same least-factor claim on acceptance, and a polynomial bound for all supplied graph and certificate bit lists. The bound includes the added mask operations in the recorded ledger. Actual addressed-machine and host costs and efficient certificate construction remain separate.

The executable fixture covers acceptance and lower semantic refusal at a positive factor and equality of recorded fees at zero factor.
