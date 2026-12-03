# Work per balanced sorting level

`RecordedSortLogBudget.sort_paid` proves that the stable recorded merge
sort charges at most
`(cap + 40) * max(1, count) * (count.size + 1)`.
Here `cap` bounds one comparison and `count.size` is the number of
binary digits of the list length. Each merge level has linear recorded
cost and the two reached splits fit one fewer level.

`BinaryLargestQuota.paid_log` combines this sorting bound with the
existing exact binary summation bound for the reached top quota.
`MeasuredSortedQuota.run_spec_arcLog` uses the actual original arc count
as the sorting and top-quota list bound. It retains the same predicate
and executable result. The ambient adjacency scan, total and mandatory
mask charges remain in the budget. Full addressed-machine bit time
remains open.
