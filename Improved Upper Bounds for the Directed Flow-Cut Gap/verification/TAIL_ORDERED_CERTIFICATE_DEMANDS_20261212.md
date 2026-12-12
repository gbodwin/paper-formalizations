# Accumulate reached demand-check fees in tail position

The compiled ordered demand loop carries a running fee. At each reached
demand it reads the endpoints and closure entry, adds the same charges,
and returns immediately at the same first rejection. Success adds the
same terminal charge.

Lean proves equality of the complete Boolean and recorded fee for both
the old recursive loop and the accumulator starting at zero. The six
existing native cases return the exact same totals, including an early
failure after a successful check. The result concerns this loop and
the recorded cost model.
