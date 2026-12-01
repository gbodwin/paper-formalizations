import OnlineReachabilityPreservers.SteinerUnaryOriginalLateHubPurchases
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchaseOnline
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThickMissReplay

/-! The three original-input late outputs describe the same sampled Section 5 graph. -/

namespace OnlineReachabilityPreservers

private abbrev LateGraphRows (n : ℕ) := List (Fin n × Fin n)
private abbrev LateGraphSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

private theorem lateGraphSample {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (seed : LateGraphSeed G height) :
    let fields := completeSteinerSeedFieldLists G height (steinerEarlyCoordinateIndex G height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex G) seed
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    (draws.map Prod.fst).toFinset=sampledVertices seed.1.2.1 := by
  intro fields draws
  have order : draws.map Prod.fst=List.ofFn seed.1.2.1 := by
    simp only [draws,fields,completeSteinerSeedFieldLists,List.map_ofFn,Function.comp_def,Equiv.symm_apply_apply]
  rw [order]
  ext v
  simp only [List.mem_toFinset,List.mem_ofFn,sampledVertices,Finset.mem_image,Finset.mem_univ,true_and]

private theorem lateGraphPrefix {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (bits : Fin (steinerBitBudget G height) → Bool) (external : List Bool) :
    (List.ofFn bits++external).take (steinerBitBudget G height)=List.ofFn bits := by
  have size : (List.ofFn bits).length=steinerBitBudget G height := List.length_ofFn
  nth_rw 1 [← size]
  rw [List.take_append_of_le_length le_rfl,List.take_length]

/-- The typed hub rows, thin rows and missed-thick marker give the exact late graph for one shared seed. -/
theorem steinerUnaryOriginalLateGraph_correct {n : ℕ} (height : ℕ) (graph : LateGraphRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : LateGraphSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (early : EarlySteinerRule graph.toFinset) (revealed : LateGraphRows n)
    (feasible : ∀ demand ∈ revealed, Reach graph.toFinset demand.1 demand.2) :
    let tape := List.ofFn bits++external
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let saved := steinerUnaryLateHubSeedPrefix graph tape
    let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
    let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
    let marks := steinerUnaryLateThickMissReplayMarks height graph tape revealed []
    let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
      (steinerUnaryLateThickMissReplayHalted height saved marks [])
    ∃ hubRows thinRows : LateGraphRows n,
      hub.stk 711=encodeSteinerUnaryCutRowStream hubRows ∧
      thin.stk 246=encodeSteinerUnaryThinReplyFoldArcs thinRows ∧
      (if (thick.stk 66).isEmpty then hubRows.toFinset∪thinRows.toFinset else graph.toFinset)=
        assembledSteiner early 0 (steinerThinThreshold n) (sampledVertices seed.1.2.1) seed.1.2.2 revealed := by
  intro tape raw saved hub thin marks thick
  let G := graph.toFinset
  let H := sampledVertices seed.1.2.1
  let initial : SteinerPhaseTraces (Fin n) := ⟨[],[],[]⟩
  let trace := steinerPhaseTraces early 0 H revealed
  let fields := completeSteinerSeedFieldLists G height (steinerEarlyCoordinateIndex G height)
    (steinerVertexIndex (Fin n)) (steinerArcIndex G) seed
  have enough : steinerBitBudget G height≤tape.length := by
    simp only [tape,List.length_append,List.length_ofFn]
    exact Nat.le_add_right _ _
  have reads : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget G height))=some fields := by
    rw [lateGraphPrefix G height bits external,← steinerGraphSeedFieldsOfTape_source height graph
      (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n)) (steinerArcIndex G),decoded]
    rfl
  let chosen := ((fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))).map Prod.fst).toFinset
  have sampleEq : chosen=H := lateGraphSample G height seed
  let hubRows := steinerUnaryLateHubReplayPurchaseRows height graph tape ([],[]) revealed
  have savedHub : hubRows.toFinset=hubPreserver G chosen (revealed.foldl (steinerPhaseStep early 0 chosen) initial).hits :=
    steinerUnaryOriginalLateHubPurchases_graph height graph tape early 0 initial revealed rfl enough reads (Nat.zero_le _)
  rw [sampleEq] at savedHub
  change hubRows.toFinset=hubPreserver G H trace.hits at savedHub
  obtain ⟨thinRows,thinTape,savedThin⟩ := steinerUnaryOriginalLateThinPurchasesAnswer_graph height graph tape external seed revealed feasible
  have selected : steinerUnaryLateThinReplayRows height graph tape [] revealed=(revealed.foldl (steinerPhaseStep early 0 chosen) initial).thin :=
    steinerUnaryOriginalLateThinPhase_selected height graph tape early 0 initial revealed rfl enough reads (Nat.zero_le _)
  rw [sampleEq] at selected
  change steinerUnaryLateThinReplayRows height graph tape [] revealed=trace.thin at selected
  rw [selected] at savedThin
  have thickFlag : steinerUnaryOriginalLateThickMisses height graph tape revealed =
      (revealed.foldl (steinerPhaseStep early 0 chosen) initial).thin.any
        (fun d => decide (steinerThinThreshold n<(reachInterval G d).card)) :=
    steinerUnaryOriginalLateThickMisses_phase height graph tape early 0 initial revealed rfl enough reads (Nat.zero_le _)
  rw [sampleEq] at thickFlag
  change steinerUnaryOriginalLateThickMisses height graph tape revealed =
    trace.thin.any (fun d => decide (steinerThinThreshold n<(reachInterval G d).card)) at thickFlag
  have markerTape : (thick.stk 66).isEmpty=(!steinerUnaryOriginalLateThickMisses height graph tape revealed) :=
    (steinerUnaryOriginalLateThickMissReplay_tapes height graph tape revealed [] []).1
  have directedHub := (steinerUnaryOriginalLateHubPurchases_tapes height graph tape revealed).1
  refine ⟨hubRows,thinRows,directedHub,thinTape,?_⟩
  rw [savedHub,savedThin,markerTape,thickFlag,assembledSteiner_zero_cutoff]
  change (if !(trace.thin.any (fun d => decide (steinerThinThreshold n<(reachInterval G d).card))) then _ else _) =
    (if trace.thin.any (fun d => decide (steinerThinThreshold n<(reachInterval G d).card)) then G
      else hubPreserver G H trace.hits ∪
        thinRoundRun G (thinRoundingFactor (Fintype.card (Fin n)) (steinerThinThreshold n)) seed.1.2.2 trace.thin)
  rw [Fintype.card_fin]
  cases trace.thin.any (fun d => decide (steinerThinThreshold n<(reachInterval G d).card)) <;> rfl

end OnlineReachabilityPreservers
