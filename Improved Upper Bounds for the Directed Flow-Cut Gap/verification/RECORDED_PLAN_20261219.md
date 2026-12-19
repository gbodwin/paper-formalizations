# Reading a cut from a locally generated fractional trace

The caller gives a graph word, a confidence word and a finite tape.
[SourcePlanTrace](../DirectedFlowCutGap/SourcePlanTrace.lean) parses
the source. It serializes the vertex instance directly or first forms
the edge model's line graph. It then places the [reversible dispatch
record](STATE_TRACE_WIRE_20261219.md) before the caller's tape. A single
polynomial in the original graph word length bounds the number of bits
added in either model.

[RecordedPlanFrames.both](../DirectedFlowCutGap/RecordedPlanFrames.lean)
recovers the fractional plan and the remaining bits, then runs the
rounding and selection procedures on those bits. Both procedures give
the exact optional frame bytes of the checked solver. This includes
malformed input, shortage of randomness and every bit of the returned
suffix. The equality compares the incoming graph word with its own
record. The frame reader does not authenticate a supplied trace.

[RecordedPlanSampler](../DirectedFlowCutGap/RecordedPlanSampler.lean)
instead places the confidence word after the record. It recovers both
and passes the prepared plan to the retry loop. Its output agrees with
the direct sampler for every bit action in every monad. With fair bits
it therefore stops at the first sufficient prefix and produces a valid
answer. For parsed instances admitting a feasible fractional cut, one
constant works for both graph models in the simultaneous comparison
against all feasible fractional cuts. The failure probability is at most
max(1,n) raised to minus the numerical confidence.

The trace construction is an alternative implementation of the
observation. The proof bounds the number of bits added, and does not
establish a time bound for building or decoding that trace. An empty
graph in either model already adds 22,590 bits. The single vertex with
unit price and no demands adds 101,452 bits. The test checks the
actual record, the exact five-bit unread suffix, and the first sampler
frame with no calls to the bit action. It also checks four malformed
sources before drawing.

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.RecordedPlanSampler
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/RecordedPlanAudit.lean"
lake env lean -j1 -s65536 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/RecordedPlanSmoke.lean"
```
