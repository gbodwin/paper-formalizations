import OnlineReachabilityPreservers.SteinerForestAncestorAddresses
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedLowCellsMachine

/-! Relate fixed-width decoded early cells to the exact ranked tier verdict. -/

namespace OnlineReachabilityPreservers

/-- A draw's high zero padding has no effect on the running capacity code or the decision. -/
theorem steinerForestHistoryBitScan_congr_drawValues (sampleTier tier : ℕ) (state : ℕ × Bool)
    {left right : List (List Bool × List Bool)}
    (same : List.Forall₂ (fun a b => a.1 = b.1 ∧ binaryWordValue a.2 = binaryWordValue b.2) left right) :
    steinerForestHistoryBitScan sampleTier tier state left = steinerForestHistoryBitScan sampleTier tier state right := by
  induction same generalizing state with
  | nil => rfl
  | @cons a b left right matchWord _ ih =>
    simp only [steinerForestHistoryBitScan,List.foldl_cons,matchWord.1,matchWord.2]
    exact ih _

private theorem tierSeedHistoryValues (cells : List (List Bool)) (size : ℕ) {left right : List SteinerRankedHistoryDraw}
    (same : List.Forall₂ (fun a b => a.row = b.row ∧ a.column = b.column ∧
      binaryWordValue a.draw = binaryWordValue b.draw) left right) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ binaryWordValue a.2 = binaryWordValue b.2)
      (steinerRankedHistoryRows cells size left) (steinerRankedHistoryRows cells size right) := by
  induction same with
  | nil => exact .nil
  | @cons a b left right matchDraw _ ih =>
    apply List.Forall₂.cons _ ih
    refine ⟨?_,matchDraw.2.2⟩
    simp only [steinerRankedHistoryCapacityWord,steinerUnaryCountedCapacityReadAnswer,matchDraw.1,matchDraw.2.1]

/-- Equal numerical draws at the same copied addresses give exactly the same tier output. -/
theorem steinerUnaryForestRankedTierAnswer_congr_drawValues {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (sampleTier tier parent : ℕ) {firstRoot secondRoot : List Bool} {first second : List SteinerRankedHistoryDraw}
    (rootValue : binaryWordValue firstRoot = binaryWordValue secondRoot)
    (drawValues : List.Forall₂ (fun a b => a.row = b.row ∧ a.column = b.column ∧
      binaryWordValue a.draw = binaryWordValue b.draw) first second) :
    steinerUnaryForestRankedTierAnswer h graph arrivals ⟨sampleTier,tier,parent,firstRoot,first⟩ =
      steinerUnaryForestRankedTierAnswer h graph arrivals ⟨sampleTier,tier,parent,secondRoot,second⟩ := by
  let cells := steinerForestIntrinsicCapacityCells graph.toFinset h arrivals
  let size := steinerForestNetworkSize n h
  let state := (parent,decide (binaryWordValue secondRoot < 2^tier))
  change ((steinerUnaryForestHistoryBitScanAnswer sampleTier tier (parent,decide (binaryWordValue firstRoot < 2^tier))
    (steinerRankedHistoryRows cells size first)).map steinerOriginalRankedHistoryWire).map Sum.inr =
    ((steinerUnaryForestHistoryBitScanAnswer sampleTier tier state (steinerRankedHistoryRows cells size second)).map
      steinerOriginalRankedHistoryWire).map Sum.inr
  rw [rootValue]
  change ((steinerUnaryForestHistoryBitScanAnswer sampleTier tier state (steinerRankedHistoryRows cells size first)).map
    steinerOriginalRankedHistoryWire).map Sum.inr = _
  simp only [steinerUnaryForestHistoryBitScanAnswer,
    steinerForestHistoryBitScan_congr_drawValues sampleTier tier state (tierSeedHistoryValues cells size drawValues)]

/-- The root and nonroot requests use exactly the draw positions in the early field. -/
def steinerForestRankedTierInputFromCells {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (cells : List (List Bool)) : SteinerForestRankedTierInput :=
  let width := (forestScale G h).log2+1
  let base := steinerForestTierSeedBase n h width trial.val root.val tier.val
  let draws := (steinerForestAncestorAddresses root side node).map fun address =>
    let slot := steinerForestAncestorSeedAddress n h base side address.historyRank
    ⟨address.row,address.column,(cells[slot]?).getD []⟩
  ⟨width,tier.val,tier.val+1,(cells[base]?).getD [],draws⟩

private theorem tierSeedCellValue {count width : ℕ} (words : Fin count → Fin (2^width)) (index : ℕ) :
    binaryWordValue (((List.ofFn fun i => steinerSeedValueWord (words i))[index]?).getD []) =
      binaryWordValue (if valid : index < count then (words ⟨index,valid⟩).val.bits else []) := by
  by_cases valid : index < count
  · simp only [List.getElem?_ofFn,dite_eq_left valid,Option.getD_some,steinerSeedValueWord_value,steinerUnaryBinaryWord_value]
  · simp only [List.getElem?_ofFn,dite_eq_right valid,Option.getD_none]

private theorem tierSeedForallMap {A B C : Type*} {relation : B → C → Prop} (first : A → B) (second : A → C)
    (same : ∀ a, relation (first a) (second a)) (values : List A) :
    List.Forall₂ relation (values.map first) (values.map second) := by
  induction values with
  | nil => exact .nil
  | cons a rest ih => exact .cons (same a) ih

/-- The full-width cells and the canonical short words give the same exact native result. -/
theorem steinerUnaryForestRankedTierAnswer_fixedWidth {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (words : IndexedEarlySeedWords graph.toFinset h) :
    steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInputFromCells h graph.toFinset
      trial root tier side node (List.ofFn fun i => steinerSeedValueWord (words i))) =
      steinerUnaryForestRankedTierAnswer h graph arrivals
        (steinerForestRankedTierInputFromWords h graph.toFinset trial root tier side node words) := by
  let base := steinerForestTierSeedBase n h ((forestScale graph.toFinset h).log2+1) trial.val root.val tier.val
  let cells := List.ofFn fun i => steinerSeedValueWord (words i)
  let fixed (a : SteinerForestAncestorAddress) : SteinerRankedHistoryDraw :=
    ⟨a.row,a.column,(cells[steinerForestAncestorSeedAddress n h base side a.historyRank]?).getD []⟩
  let short (i : ℕ) := if fits : i < Fintype.card (EarlySeedCoordinate graph.toFinset h) then (words ⟨i,fits⟩).val.bits else []
  let canonical (a : SteinerForestAncestorAddress) : SteinerRankedHistoryDraw :=
    ⟨a.row,a.column,short (steinerForestAncestorSeedAddress n h base side a.historyRank)⟩
  let addresses := steinerForestAncestorAddresses root side node
  change steinerUnaryForestRankedTierAnswer h graph arrivals
    ⟨_,tier.val,tier.val+1,(cells[base]?).getD [],addresses.map fixed⟩ =
    steinerUnaryForestRankedTierAnswer h graph arrivals ⟨_,tier.val,tier.val+1,short base,addresses.map canonical⟩
  apply steinerUnaryForestRankedTierAnswer_congr_drawValues
  · exact tierSeedCellValue words base
  · apply tierSeedForallMap
    intro a
    exact ⟨rfl,rfl,tierSeedCellValue words _⟩

/-- The cells produced by the original decoder yield the decision of its exact typed sample. -/
theorem steinerUnaryForestRankedTierAnswer_decodedCells {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (bits : List Bool) :
    let G := graph.toFinset
    let coordinates := finSteinerEarlyCoordinateIndexWithWordWork G h ((forestScale G h).log2+1) rfl
    (steinerGraphSeedFieldsOfTape h graph bits).map (fun fields =>
      steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInputFromCells h G
        trial root tier side node (fields.1.map steinerSeedValueWord))) =
    (decodeCompleteSteinerSeed G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) bits).map (fun decoded =>
      steinerUnaryForestRankedTierAnswer h graph arrivals
        (steinerForestRankedTierInput h graph root side node tier (decoded.1.1 trial root tier))) := by
  let G := graph.toFinset
  let width := (forestScale G h).log2+1
  let coordinates := finSteinerEarlyCoordinateIndexWithWordWork G h width rfl
  change (steinerGraphSeedFieldsOfTape h graph bits).map _ =
    (decodeCompleteSteinerSeed G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) bits).map _
  rw [← steinerGraphSeedFieldsOfTape_source h graph coordinates (finSteinerVertexIndex n) (steinerArcIndex G) bits,
    Option.map_map]
  cases decodeCompleteSteinerSeed G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) bits with
  | none => rfl
  | some decoded =>
    let words : IndexedEarlySeedWords G h := fun i => earlySeedCoordinates G h decoded.1.1 (coordinates.symm i)
    simp only [Option.map_some,Option.some.injEq,Function.comp_def,completeSteinerSeedFieldLists,List.map_ofFn]
    change steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInputFromCells h G trial root
      tier side node (List.ofFn fun i => steinerSeedValueWord (words i))) = _
    rw [steinerUnaryForestRankedTierAnswer_fixedWidth,steinerForestRankedTierInputFromWords_eq]
    congr 2
    change (words (coordinates (trial,root,tier,none)),fun part point => words (coordinates (trial,root,tier,some (part,point)))) = _
    simp only [words,Equiv.symm_apply_apply]
    rfl

end OnlineReachabilityPreservers
