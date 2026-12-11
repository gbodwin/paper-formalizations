# Retained endpoint words in the exact edge-factor fallback

The new scalar driver encodes the original upper endpoint once and uses
the resulting word as the input to the addressed size program. It also
keeps the lower and upper endpoint words across all recursive trials.
Each reached midpoint uses the single-frame addressed program and only
its numeric oracle argument is decoded. An accepted midpoint becomes the
next upper word. A rejected midpoint enters the addressed successor and
its result becomes the next lower word. The return decodes the final
lower word. A rejection can advance by one without exceeding the
current upper value, so the endpoint and midpoint word widths remain
within the initial width throughout the run.

Lean proves that the retained word search preserves the factor, trial
count and exact charged oracle ledger. Its monotone control allowance
is at most the typed single-frame search allowance for positive widths.
This is a comparison of the proved allowances. The runtime still uses
host recursion and transitions between addressed program calls.

The verified exact typed factor, both fallback cut histories, and the
complete original literal result and unread tape follow through the
same checked support and literal refinements. Tests cover padded
endpoints, exhausted fuel, a mixed three-trial run, the two-trial odd
cycle, the 31 ordered processed cuts, and the short and malformed
literal routes. The reached literal fallback is covered by the
refinement theorem. The general exact oracle remains exhaustive.
