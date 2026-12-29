# Verification history

The v20 directory, reviewed-manifest.json, reviewed-bundle.sha256, core-modules.tsv and Local18-original.log describe the frozen inputs. Paths in reviewed-bundle.sha256 refer to the predecessor archive. The old crosswalk and review in v20 predate the approved clarifications. Use the root SCOPE.md, REVIEW.md and map.tsv for the integrated edition.

The core comprises 216 implementation modules and the aggregate SubsetFT. Each source and compiled core module was matched to core-modules.tsv. The incremental check in integration.log covers Local18 and Approved against that same core. It includes fresh kernel replay of each added module, a recursive axiom audit across the combined import and hashes of the new sources and checking code. From the project root, bash verify.sh reproduces all checks from source in an empty build directory.
