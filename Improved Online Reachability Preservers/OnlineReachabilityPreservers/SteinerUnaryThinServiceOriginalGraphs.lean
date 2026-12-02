import OnlineReachabilityPreservers.SteinerUnaryThinPreparedArrivals
import OnlineReachabilityPreservers.SteinerUnaryThinServiceSelectionClock

/-! Identify the actual original-input selector's output with the interval-thin controller. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

/-- Encode a single threshold per original arc in canonical arc rank order. -/
def steinerUnaryThinServiceThresholdRows {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G) :
    List (BinaryThinThresholdRow n) :=
  steinerUnaryThinCacheCanonicalSamples G fun rank => (sample ((steinerArcIndex G).symm rank),0)

/-- The typed row list returned by the original-input selector with these thresholds. -/
def steinerUnaryThinServiceOriginalRows {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ) (sample : ThinSample G)
    (arrivals : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  steinerUnaryThinSelectedRowsForFactor G (thinRoundingFactor n (min n cutoff)) sample (fun _ => 0)
    (thinStandaloneArrivals G cutoff arrivals)

theorem steinerUnaryThinServiceOriginalRows_set {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ) (sample : ThinSample G)
    (arrivals : List (Fin n × Fin n)) :
    (steinerUnaryThinServiceOriginalRows G cutoff sample arrivals).toFinset =
      steinerUnaryThinPreparedGraph G (min n cutoff) sample arrivals := by
  simp only [steinerUnaryThinServiceOriginalRows,steinerUnaryThinPreparedGraph,thinStandaloneArrivals_clip]

/-- The selected directed rows occupy the native machine's designated output tape. -/
theorem steinerUnaryThinServiceSelectionHalted_output {n : ℕ}
    (replayed : steinerUnaryThinServiceReplayMachine.Cfg) (rows : List (Fin n × Fin n)) (marks : List SteinerThinTraceSymbol) :
    (steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs rows) marks).stk
      steinerUnaryThinServiceSelectionMachine.k₁ =
      (encodeSteinerUnaryCutRowStream rows).map (fun word => Sum.inr (Sum.inl word)) := by
  change ((encodeSteinerUnaryCutRowStream rows).map Sum.inr).map _ =
    (encodeSteinerUnaryCutRowStream rows).map _
  rw [List.map_map]
  rfl

/-- The polynomial native run returns the canonical-sample graph on the original input tapes. -/
noncomputable def steinerUnaryThinServiceSelectionMachine_sampled {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (sample : ThinSample graph.toFinset) :
    let G := graph.toFinset
    let cutoff := binaryWordValue bits
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals G cutoff requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n cutoff)
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n G.card
    let samples := steinerUnaryThinServiceThresholdRows G sample
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample (fun _ => 0) kept
    let replayed := steinerUnaryThinServiceReplayHalted raw bits n history (encodeSteinerUnaryCutRowStream kept)
      factor (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord
      (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := steinerUnaryThinServiceOriginalRows G cutoff sample requests
    EvalsToInTime steinerUnaryThinServiceSelectionMachine.step
      (steinerUnaryThinServiceSelectionStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (some (steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs selected)
        (steinerUnaryThinReplyFoldMarkers replies)))
      (steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples)) := by
  intro G cutoff raw kept history factor arcs keys cells samples sampleWord result replies replayed selected
  exact steinerUnaryThinServiceSelectionMachine_polytime graph requests bits samples

/-- With the same threshold vector on each prefix, the original-input output satisfies
the checked interval-thin preservation, irrevocability, and expected edge bound. -/
theorem theorem19_thin_native_original_interval {n : ℕ} (G Z : Arcs (Fin n)) (sub : Z⊆G) (cutoff : ℕ)
    (requests : List (Fin n × Fin n))
    (feasible : ∀ d∈requests, (reachInterval G d).card≤cutoff → Reach Z d.1 d.2) :
    let output (sample : ThinSample G) (D : List (Fin n × Fin n)) :=
      (steinerUnaryThinServiceOriginalRows G cutoff sample D).toFinset
    let thin (D : List (Fin n × Fin n)) := D.filter fun d => decide ((reachInterval G d).card≤cutoff)
    let factor := thinRoundingFactor n (min n cutoff)
    (∀ sample D, D<+:requests → output sample D⊆G ∧ Preserves G (output sample D) (thin D)) ∧
    (∀ sample D E, D<+:E → E<+:requests → output sample D⊆output sample E) ∧
    thinMean G (fun sample => output sample requests)≤((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card := by
  have representation : ∃ graph : {rows : List (Fin n × Fin n) // rows.Nodup}, graph.val.toFinset=G := by
    refine ⟨⟨steinerPresentArcQueries G,steinerPresentArcQueries_nodup G⟩,?_⟩
    ext arc
    rw [List.mem_toFinset,steinerPresentArcQueries_mem]
  obtain ⟨graph,rfl⟩ := representation
  intro output thin factor
  let clipped := min n cutoff
  have legal (d : Fin n × Fin n) (on : d∈requests) (short : (reachInterval graph.val.toFinset d).card≤clipped) :
      Reach Z d.1 d.2 :=
    feasible d on (short.trans (min_le_right _ _))
  have filters (D : List (Fin n × Fin n)) :
      (D.filter fun d => decide ((reachInterval graph.val.toFinset d).card≤clipped))=thin D := by
    apply List.filter_congr
    intro d _
    change decide ((reachInterval graph.val.toFinset d).card≤min n cutoff) =
      decide ((reachInterval graph.val.toFinset d).card≤cutoff)
    rw [min_comm n cutoff]
    have equivalence := thinInterval_clipped_iff graph.val.toFinset d cutoff
    by_cases fits : (reachInterval graph.val.toFinset d).card≤cutoff
    · simp only [fits,equivalence.mpr fits,decide_true]
    · have wide : ¬ (reachInterval graph.val.toFinset d).card≤min cutoff n :=
        fun claim => fits (equivalence.mp claim)
      simp only [fits,wide,decide_false]
  obtain ⟨correct,grows,mean⟩ := theorem19_thin_prepared_native_graphs graph Z sub clipped requests legal
  have same (sample : ThinSample graph.val.toFinset) (D : List (Fin n × Fin n)) :
      output sample D=steinerUnaryThinPreparedGraph graph.val.toFinset clipped sample D :=
    steinerUnaryThinServiceOriginalRows_set graph.val.toFinset cutoff sample D
  refine ⟨?_,?_,?_⟩
  · intro sample D part
    rw [same sample D,← filters D]
    exact correct sample D part
  · intro sample D E growsTo on
    rw [same sample D,same sample E]
    exact grows sample D E growsTo on
  · simp only [same]
    exact mean

end OnlineReachabilityPreservers
