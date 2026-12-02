import OnlineReachabilityPreservers.SteinerUnaryThinServiceSelection

/-! Charge the native graph selector using the original tape lengths. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinSelectionReplay := steinerUnaryThinServiceReplayMachine

private noncomputable def thinSelectionClockScale (growth : ℕ) (clock : Polynomial ℕ) : Polynomial ℕ :=
  (1+Polynomial.C (7*growth))*clock+8

private theorem thinSelectionClockScale_eval (growth size : ℕ) (clock : Polynomial ℕ) :
    (thinSelectionClockScale growth clock).eval size=clock.eval size+7*(growth*clock.eval size)+8 := by
  simp only [thinSelectionClockScale,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_ofNat,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

/-- The raw-input replay bound also pays for all native selection phases after a linear increase. -/
noncomputable def steinerUnaryThinServiceSelectionClock : Polynomial ℕ :=
  thinSelectionClockScale (steinerFinTM2PushBound ThinSelectionReplay) steinerUnaryThinServiceReplayClock

private theorem thinSelectionRoundedWord_le {n : ℕ} (replies : List (SteinerThinServiceReply n)) :
    (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)).length≤
      (encodeSteinerUnaryThinReplyRecords replies).length := by
  induction replies with
  | nil => rfl
  | cons reply rest prior =>
    have rows : steinerThinReplyFoldRoundedRows (reply::rest) =
        steinerThinReplyFoldRoundedRows rest++reply.rounded := by
      simp only [steinerThinReplyFoldRoundedRows,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    have bytes (a b : List (Fin n × Fin n)) :
        (encodeSteinerUnaryThinReplyFoldArcs (a++b)).length =
          (encodeSteinerUnaryThinReplyFoldArcs a).length+(encodeSteinerUnaryThinReplyFoldArcs b).length := by
      simp only [encodeSteinerUnaryThinReplyFoldArcs,encodeSteinerUnaryCutRowStream,List.map_append,
        encodeSteinerUnaryArcRows_append,List.length_map,List.length_append]
    rw [rows,bytes]
    have one : (encodeSteinerUnaryThinReplyFoldArcs reply.rounded).length ≤
        (encodeSteinerUnaryThinServiceRecord reply.miss reply.rounded reply.cuts).length := by
      change (encodeSteinerUnaryThinReplyFoldArcs reply.rounded).length≤
        (List.cons _ (encodeSteinerUnaryThinReplyFoldArcs reply.rounded++_)).length
      simp only [List.length_cons,List.length_append]
      omega
    simp only [encodeSteinerUnaryThinReplyRecords,List.flatMap_cons,List.length_append] at prior ⊢
    omega

private theorem thinSelectionChooseTime_le (marks original rounded : List SteinerThinTraceSymbol) :
    steinerUnaryThinReplyChooseGraphTime marks original rounded≤rounded.length+2*original.length+4 := by
  unfold steinerUnaryThinReplyChooseGraphTime
  split <;> omega

private theorem thinSelectionAllowance {clock growth archive original rounded choose : ℕ}
    (recording : archive≤growth*clock) (fallback : original≤growth*clock)
    (word : rounded≤archive) (selection : choose≤rounded+2*original+4) :
    clock+(2*archive+2)+(2*archive+1)+choose+1≤clock+7*(growth*clock)+8 := by
  omega

/-- The exact graph-selection run takes polynomial transitions in its five original tape lengths. -/
noncomputable def steinerUnaryThinServiceSelectionMachine_polytime {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
    let G := graph.toFinset
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals G (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n G.card
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let replies := steinerThinServiceRepliesFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let marks := steinerUnaryThinReplyFoldMarkers replies
    let replayed := steinerUnaryThinServiceReplayHalted raw bits n history (encodeSteinerUnaryCutRowStream kept)
      factor (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord
      (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := encodeSteinerUnaryThinReplyFoldArcs (steinerUnaryThinServiceReplaySelectedRows arcs replies)
    EvalsToInTime steinerUnaryThinServiceSelectionMachine.step
      (steinerUnaryThinServiceSelectionStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (some (steinerUnaryThinServiceSelectionHalted replayed selected marks))
      (steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples)) := by
  intro G raw kept history factor arcs keys cells sampleWord result replies marks replayed selected
  let original := encodeSteinerUnaryThinReplyFoldArcs arcs
  let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
  let size := steinerUnaryThinServiceReplayInputLength graph requests bits samples
  let clock := steinerUnaryThinServiceReplayClock.eval size
  let growth := steinerFinTM2PushBound ThinSelectionReplay
  let start := steinerUnaryThinServiceReplayStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord
  have replay := steinerUnaryThinServiceReplayMachine_polytime graph requests bits samples
  change EvalsToInTime ThinSelectionReplay.step start (some replayed) clock at replay
  have outputBound (port : ThinSelectionReplay.K) (empty : start.stk port=[]) :
      (replayed.stk port).length≤growth*clock := by
    have paid := steinerFinTM2FrameLength_le ThinSelectionReplay replay port
    simpa only [empty,List.length_nil,Nat.zero_add] using paid
  have archive : result.1.length≤growth*clock := by
    have bound := outputBound 177 rfl
    let tag : SteinerThinTraceSymbol → Unit ⊕ SteinerThinAdmissionSymbol :=
      Sum.elim Sum.inl (fun word => Sum.inr (Sum.inl word))
    change (result.1.reverse.map tag).length≤growth*clock at bound
    simpa only [List.length_reverse,List.length_map] using bound
  have originalBound : original.length≤growth*clock := by
    have bound := outputBound 91 rfl
    change (((encodeSteinerUnaryCutRowStream arcs).reverse.map Sum.inl).map Sum.inr).length≤growth*clock at bound
    simpa only [original,encodeSteinerUnaryThinReplyFoldArcs,List.length_map,List.length_reverse] using bound
  have records : result.1=encodeSteinerUnaryThinReplyRecords replies :=
    steinerThinServiceRepliesFrom_archive arcs keys G.card.bits factor.bits samples G.card kept cells
  have retained : rounded.length≤result.1.length := by
    rw [records]
    exact thinSelectionRoundedWord_le replies
  have choice := thinSelectionChooseTime_le marks original rounded
  have execution := steinerUnaryThinServiceSelectionMachine_run graph requests bits samples
  refine ⟨execution.toEvalsTo,execution.steps_le_m.trans ?_⟩
  change clock+(2*result.1.length+2)+(2*result.1.length+1)+steinerUnaryThinReplyChooseGraphTime marks original rounded+1≤_
  calc
    _ ≤ clock+7*(growth*clock)+8 := thinSelectionAllowance archive originalBound retained choice
    _ = steinerUnaryThinServiceSelectionClock.eval size :=
      (thinSelectionClockScale_eval growth size steinerUnaryThinServiceReplayClock).symm

end OnlineReachabilityPreservers
