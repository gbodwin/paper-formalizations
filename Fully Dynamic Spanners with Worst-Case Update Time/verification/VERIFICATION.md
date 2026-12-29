# Verification record

## Original proof roots

Lean 4.34.0 with mathlib 5ed2965256430c3649e86755f9576b54eca72435. All dependency revisions matched the lock. The prior paper-only package, SHA-256 e8455f50f545f517ad757f46ac7249dcb840115985eb53913dc1a7dc5423b66a, was checked against its 114-file manifest. Every proof in its 109-module import closure is preserved byte for byte. The new package includes seven new adaptive modules with 494 lines, a joint import and the three original Bernoulli and snapshot modules.

| Check | Result |
| --- | --- |
| Fresh compilation | 120 local proof modules plus AuditApproved in a clean output tree, with autoImplicit disabled and warnings fatal |
| Recursive axiom audit | 3,263 declarations in 118 defining modules. Align and Approved are import-only. |
| Direct dependency walk | 3,195 kernel roots and 21,584 visited constants. The other 68 declarations are separately identified compiler-generated partial recursion helpers. No such helper is reachable from the kernel roots. |
| Allowed and observed foundations | propext, Classical.choice, Quot.sound |
| Placeholder and bypass scan | All 123 original Lean files including the audit and two test drivers |
| Modular kernel replay | 22 local modules in 155.23 s |
| Empty-environment replay | Approved and transitive imports in 437.08 s, DynamicSpanners.Snapshots and transitive imports in 1000.37 s |
| Resources for builds, replay and audit | 2257.96 summed process wall seconds, 2411.21 CPU seconds and 5,007,156 KiB peak single-child RSS |

The normalized log concatenates four successful invocations. Child CPU accounting restarts between them. Independent branches overlapped. The included verifier uses serial compilation. The separate audit and test programs do not supply mathematical premises to either root.

## Original differential execution

```
Differential match 11 streams 268 edits, 11 fields each, both charges exact
{'free head': 546, 'free tail': 619, 'hit': 150, 'length three': 4, 'miss': 118, 'multiple colors': 33, 'reoriented': 121, 'swaps': 105, 'zero quota': 75}
Density match 18 streams 1128 edits, 10 fields each {'hit': 597, 'carry': 133, 'promotions': 510, 'miss': 531, 'deleted before copy': 244, 'unpaid paths': 1972}
```

The first Lean driver uses the vertex and incoming records, pair membership, packed rows, residual, head-key table and record charges. Its Python oracle rebuilds the answers from the graph. The second compares ordered prefixes, overflow, residual, active and building sets, outstanding suffix, width, book cardinality, spokes and the full set of rows. It exercises actual packing and suffix operations. Independent Python reconstruction additionally checks both path bounds by graph search on hit states. It does not compare a compiled version of the noncomputable mathematical spanner definitions. The cursor as a linked list and dictionary operation costs are analytic.

A distinct AI reviewer checked the source-facing conclusions, the adaptive construction, the exact overview tradeoff and the final suffix proof. Its concern about new insertions interfering with a scan was resolved by prepending arrivals before the cursor and mirroring immediately. No human proof review is claimed. The mathematical scope and remaining implementation assumptions are in the paper directory.

## Integrated §3.3 variant

The paper now includes 122 proof modules. Approved and DynamicSpanners.Snapshots jointly cover the original 120. The third root DoubleStar adds Outgoing and DoubleStar and shares four original dependencies. CheckOutgoing is a separate audit driver. The verifier compiles each proof module once, runs both audit drivers, replays the three roots from empty environments and runs all three test scripts.

The source bytes of every Lean file, including both audit drivers, match their strictly verified inputs. The release retains the original two sets of execution logs. The integration check verifies file identities, imports, replay coverage, the verifier’s planned commands and the assembled manifests. No new proof run is claimed.

The [outgoing verification log](outgoing-verification.log) records strict compilation, two axiom checks on all 43 added declarations, 4,858 reachable constants and a successful empty-environment replay of DoubleStar in 334.94 seconds. The observed foundations are propext, Classical.choice and Quot.sound. The [independent enumeration](outgoing-checks.log) reports 2,728 disconnected double stars with the unsampled head and 46,656 four-vertex trials, of which 44,056 satisfied the hit condition. This test is independent Python code. The outgoing snapshot repair and counterexample are Lean results. The sampling application and dynamic cost conversion in OUTGOING.md are analytic.


## Integration review

An independent AI reader compared the integrated qualification against the v1 lines 525–527 and the original residual and representative rules. The reader confirmed the distinction between the two constructions, the scope of the snapshot proofs and the analytical conversion, and preservation of the primary theorem files. The independent reader did not rerun proofs. All 126 Lean files in this release match the two verified inputs byte for byte. Of the 129 original paper files only SCOPE.md and verifyApproved.py changed.
