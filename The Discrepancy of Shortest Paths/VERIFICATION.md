# Verification record

This candidate contains just one new paper directory. The base is `gbodwin/paper-formalizations` main at `7bacf7871a0dddd88d72e1ab50a219967e9464f4`. All 145 entries in the complete recursive tree were checked for collisions. Existing paths, bibliography, Lake targets and scripts are untouched. The standalone check uses this repository's toolchain and all nine package revisions from its manifest.

## Inputs and hashes

| Input | SHA-256 |
|---|---|
| Pinned v4 PDF | cd5432513b0fc48c6d55e39ba044d86d159fe208f3483119537553381a86e7b5 |
| Layout text | 3d7d4c09ab81fe14cce027a3938db512f437a27056fb11368756f0accdb022f2 |
| CP15 archive | f7d749aa61858877a7f91b3088d6e2a34276ab61d5c00d0e80f4e492f12c3956 |
| Fidelity addendum | 645df220e988e619fb41dada58c70e6d3f97ca8db83fbda8b2f5c387bd4e1373 |
| CP16 archive | 7fabed8da638457ecde80f875f30f40c514ae9f7b9db372517cf0d16fbeadb86 |
| Ordered review list | 6cb5da40e58e709324ab1e0d0a553b7ff1d2e1fbbc9549f3271d08d54592a814 |

## Execution

The fresh staged run used the original CP16 replay driver followed by a fresh supplement object directory. All 270 Lean files in this candidate were compared byte for byte with those inputs. The packaged `verify.sh` combines the same module list and checks in one standalone driver. It was syntax-checked and its coverage compared to the replay. The original receipt files retain the output of the split run. No second full build of the standalone wrapper was performed.

| Scope | Proof modules | Audited declarations |
|---|---:|---:|
| CP15 | 243 | 2,934 |
| CP16 additions | 12 | 196 |
| Review supplements | 7 | 60 |
| Positive total | 262 | 3190 |
| Separate bare-price diagnostic | 1 | 32 |

There are two additional import-only roots and five audit drivers. All positive modules and the diagnostic were built strictly and replayed by leanchecker. The import-only PathDiscrepancy root was compiled and checked via its descendants. The combined audit rechecks the allowlist recursively across the positive closure. The predecessor audit matches 55 theorem closure sizes. Audit16 checks six more closures and all 17 sampling substitutions. AuditFinal checks seven named dependency sets. The diagnostic is excluded from the positive closure.

The proof inventory is in `proofs.tsv`, review scope in `INDEPENDENT.md`, reproduction logs in `receipts/` and package digests in `SHA256SUMS`. For a quick integrity check run `sha256sum -c SHA256SUMS` in this directory.
