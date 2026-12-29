# Supplementary machine checks for 124R

The reconstruction author ran these checks during the second read. The independent reader's own work is in the separate independent-reader directory. These checks use the existing .olean files of the previously clean-built project. No tracked candidate file was changed.

* The ordinary kernel replay was rerun with Lean 4.34.0 and exited successfully. The 125 replay entries cover the 124 modules and the root. The fresh kernel replay is documented in the original pinned evidence/verify.log and was checked there. It was not rerun during this second read.
* Lean skips unsafe and partial constants during replay. The independent reader located one such generated auxiliary, Unlayered.Stretch.ball._unsafe_rec. All 1,674 theorem declarations are eligible. The recursive axiom check covers all 2,328 project declarations.
* Recompiling review/Statements.lean produced exactly the bytes of evidence/statements.log. Rerunning Audit.lean reproduced the axiom audit in the original log.
* Readback.lean avoids the cached axiom export. It scans the types and bodies available from the kernel environment using Expr.forEach, collects constants and projection references, and follows constructors and recursor families. It rejects axioms outside the standard three and incoming references to either conditional module from elsewhere. It reconstructs the project-local dependency rows for byte comparison to the archived export. The count of reachable constants includes imported code.
* compare.py checks the reviewed SHA-256 roster, theorem names and axiom sets, both ordinary replay rosters, the original fresh replay marker, and source links. Run it on a fresh archive extraction. It only reads files.

From the candidate root with the original dependencies and build available, use the following to repeat these checks. Set CHECKS to the absolute path of this supplementary directory.

```bash
set -eo pipefail
sha256sum --quiet -c SHA256SUMS
lake env lean -DautoImplicit=false -DwarningAsError=true "$CHECKS/Readback.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true review/Statements.lean | cmp - evidence/statements.log
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean > /tmp/124R-audit-repeat.log
LEAN_NUM_THREADS=2 lake env leanchecker -v Unlayered
python3 "$CHECKS/compare.py" .
sha256sum --quiet -c SHA256SUMS
```

The original project includes review/recheck.sh for a clean build and both replay modes in a separate extraction. That script updates the build log in its working copy.
