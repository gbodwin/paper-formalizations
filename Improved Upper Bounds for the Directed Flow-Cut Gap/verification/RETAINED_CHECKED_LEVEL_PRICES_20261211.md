# Retained masks and sequential price copies

`SequentialMaskedPrice.score` walks the mask and the price row together. For
a selected coordinate it copies the literal numerator and denominator bits
before passing the same stored fraction to the existing binary sum. Lean
proves equality of the raw score, including its integer fields. The recorded
bound depends on the row size and stored field width.

`RetainedCheckedLevelPrices.history` creates the eligible mask inventory and
retains its count before the reached price calls. It scores that inventory
with the stable sequential minimum. The replay proves equality of the full
ordered history with the rational reference at the matching decoded price
parameters. Its work theorem adds the one-time mask layout and count to the
price update and the per-query scan, field-copy, arithmetic and comparison
ledger. Initial level construction, eligibility filtering, and the host
representation costs have separate obligations.

The first native fixture compares exact raw numerator and denominator bits
on mixed, empty and full masks. The second preserves the nine stored cuts and
45 price checks in order and records 451 units for the one-time mask setup.
