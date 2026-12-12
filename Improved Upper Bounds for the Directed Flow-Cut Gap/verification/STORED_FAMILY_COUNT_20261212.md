# Counting stored cuts and the rejection limit

## What the machine computes

For any list of m binary words, StoredCountExecution.measure packs the list
and imports it into addressed memory. A 48-slot program follows each outer
tail once, incrementing a stored binary counter. It repeats the scan on
the resulting word. The two register values are read back in order from
the same addressed store, with the original source intact. The result is
the canonical binary encoding of m and of b, its number of binary digits.
Both are empty for zero. Counting needs no supplied count or digit bound.
The interpreter uses the packed heap length N for a limit of 40 N + 9
successful instructions, and charges for its final halt and guard.

## Why the scans are linear in instructions

For S(m) successful instructions in the inner scan and C(m) newly stored
logical cells in that scan, let h(m) count the set bits of m. Lean proves

    S(m) + 8 h(m) + 2 b = 21 m + 1
    C(m) + 2 h(m)       =  4 m + b.

These identities follow from the individual carry steps and the changes
in bit count and word length. The controller adds seven instructions to
S(m) + S(b), and two initial counter cells to C(m) + C(b). Thus both
scans combined take at most 21 m + 19 b + 9 successful instructions and
append at most 4 m + 5 b + size(b) + 2 logical cells. This bound includes
calls and returns. It is a count of reference instructions, without
assigning unit bit cost to a physical lookup. StoredCountPolynomial proves
a separate polynomial bound on recorded operations including import,
the addressed run, the final halt and both output reads, in terms of
m plus the total number of payload digits.

## Relation to the paper and the preceding query

StoredCountWire.draw builds paid-union frames for the forward solver,
checks for an empty list, and supplies the actual returned words and tape
to the bounded rejection procedure. A reached index goes through the
[64-slot addressed query](STORED_FAMILY_SEEK_20261212.md), with its own
packing and import. There is no cross-call physical heap reuse claim.
StoredCountLaw.unchanged gives exactly the same optional output bytes
as BinaryResidualDraw on every source and tape. For parsed rational
graphs, sufficient tape gives an integral cut on actual arcs with the
correct suffix. The finite fair-tape inclusion bound remains 80 f w(e),
where f is efg(n,W) at the original total. The two addressed subroutines
add polynomial recorded work to the forward solver. General search still
has an exponential support term. The bound is polynomial in source length
when the support is at most k log₂(length + 1) for fixed k.

StoredFamilyCountSmoke checks the binary reference trace for m from 0 to
32, mixed and long payloads, exact fuel failure one step short and the
carry identities through 256. It runs the full addressed counting path
on the empty family. Nonempty addressed cases are covered by the Lean
theorems. The fixture also rejects a malformed source.

The sampler still uses a separate rejection procedure. Frame construction,
preparation, search and final output assembly retain their own ledgers.
A single addressed-machine implementation and bit-time bound for the
entire solver remain open, as do efficient general exact-factor computation
and an unrestricted near-linear uniform list at the original total.
