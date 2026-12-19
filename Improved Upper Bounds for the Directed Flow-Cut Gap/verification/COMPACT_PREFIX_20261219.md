# Drawing only the bits needed for a cut

The [checked entries](../DirectedFlowCutGap/CompactCheckedPrefix.lean)
take a bit action, a graph source and a binary confidence word. Both
models use the charged parser before computing the binary cap. A malformed
source returns an empty tape and no frame without invoking the bit action.
The optional frame is distinct from an encoded infeasibility report.

On a parsed input the [loop](../DirectedFlowCutGap/CompactPrefixLoop.lean)
first tries an empty tape. A missing frame prompts another bit if fuel
remains. The solver then retries on the extended tape. This differs from
[generating the entire word](COMPACT_FRESH_20261219.md), which can be
impractical even for small inputs. For example, the common cap for a
64-bit source and numeric confidence 3 exceeds 10^128 bits. The cap
is kept in binary. No allocation of that many bits is required up front.

## What Lean proves

* `CompactCheckedPrefix.reject` proves immediate rejection for either
  failed parse with any monadic bit action.
* `CompactPrefixFrames.vertex_law` and `edge_law` identify the frame
  distribution with the image of the ideal tree. The probability model
  supplies independent fair bits. The precheck preserves this distribution
  by `CompactCheckedPrefix.accept`.
* [Validity](../DirectedFlowCutGap/CompactCheckedGuarantee.lean)
  (`CompactCheckedGuarantee.valid`) on parsed data includes a frame
  with an empty suffix. The returned tape is the first successful prefix.
  Every shorter prefix on this run failed to produce a frame. A report
  claiming infeasibility certifies the absence of a fractional solution.
  Its endpoint annotations carry no independent correctness claim.
* `CompactCheckedGuarantee.paired` covers parsed feasible instances.
  For every positive ε a shared positive C works for both graph models,
  with a separate failure probability at most max(1,n)^(-κ) in each.
  On success the returned cut costs at most
  C min(n^ε √W, n^(1/3+ε)) times the fractional cost for **every**
  feasible comparator, with W taken from that comparator.
* [The prefix ledger](../DirectedFlowCutGap/CompactPrefixBudget.lean)
  bounds draws by the graph-specific tree depth bound. The proof charges
  every copied prefix and every deterministic retry, including failed
  attempts. `CompactCheckedPrefix.all_inputs` adds the preliminary parse
  and gives a common polynomial in graph source length, confidence word
  length and numerical κ on every input, including rejections.

The counters measure recorded work. Physical allocation, the internals
of a real bit provider and complete bit time of inner solver routines
remain separate questions. A retry can still be very expensive. The
stopping rule requires a completed probe, so it cannot speed up a
deterministic computation that is slow before its first request.

## Reproduction

From the repository root, with the pinned dependencies available, run

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.CompactCheckedGuarantee
for name in CompactPrefix CompactChecked; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/${name}Audit.lean"
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/${name}Smoke.lean"
done
```

The first fixture uses a mock probe and deterministic bit counter. The
second uses the real parsers and graph solvers on selected inputs. Neither
fixture tests randomness quality. See [verification](../VERIFICATION.md)
for the independent requirements on the complete library.
