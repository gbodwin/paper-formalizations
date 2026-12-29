# Revision 20 verification receipt

See archive.txt for the exact candidate digest and scope checks. The earlier inputs, the candidate and these logs are separate artifacts. The clean and final logs have their workspace prefix removed.

* clean.log covers the fresh build of all 210 unchanged modules, the integrated Validation module and the then-current aggregate. The first pass used a new empty directory.
* integrated.log covers all six additions, the final aggregate, the full recursive audit and 40 dependency tests. The only reused outputs were the 210 byte-matched modules from the clean pass. The 210 base modules, six final modules and final aggregate all passed strict compilation and fresh kernel replay. The two aggregate runs are counted once. New inventory and source checks are in archive.txt.
* extracted-tests.log contains the final graph-oracle results from the extracted package against the checked artifacts. The scripts use Python's standard library and the pinned Lean version.
* review.md gives the independent review findings, approved changes, counterexamples, external inputs and theorem ledger. The old pin's historical vocabulary notes are superseded by this review.
* To reproduce everything in a single pass, extract the candidate separately and follow its README.
