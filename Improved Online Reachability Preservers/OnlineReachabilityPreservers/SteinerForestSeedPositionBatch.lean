import OnlineReachabilityPreservers.SteinerForestRankedTierSeedCells
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedLowCellLookupMachine
import OnlineReachabilityPreservers.SteinerUnaryHistoryRankScanMachine

/-! The ordered root and history queries recover the exact original ranked tier decision. -/

namespace OnlineReachabilityPreservers

/-- Query the root gate first, then one cell per nonroot prefix in increasing depth. -/
def steinerForestTierSeedPositions {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) : List ℕ :=
  let base := steinerForestTierSeedBase n h ((forestScale G h).log2+1) trial.val root.val tier.val
  base::(steinerForestAncestorAddresses root side node).map (fun edge => steinerForestAncestorSeedAddress n h base side edge.historyRank)

theorem steinerForestTierSeedPositions_length {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    (steinerForestTierSeedPositions h G trial root tier side node).length = node.val.length+1 := by
  simp only [steinerForestTierSeedPositions,List.length_cons,List.length_map,steinerForestAncestorAddresses_length]

/-- The batch is the ordered list of the decoder's exact coordinate positions. -/
theorem steinerForestTierSeedPositions_eq {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let position := finSteinerEarlyCoordinateIndexWithWordWork G h ((forestScale G h).log2+1) rfl
    steinerForestTierSeedPositions h G trial root tier side node =
      (position (trial,root,tier,none)).val::(List.range node.val.length).map (fun depth =>
        (position (trial,root,tier,some (side,steinerHeightNodePrefix node (depth+1)))).val) := by
  let width := (forestScale G h).log2+1
  let position := finSteinerEarlyCoordinateIndexWithWordWork G h width rfl
  let base := steinerForestTierSeedBase n h width trial.val root.val tier.val
  let edges := steinerForestAncestorAddresses root side node
  let address (edge : SteinerForestAncestorAddress) := steinerForestAncestorSeedAddress n h base side edge.historyRank
  let exactPosition (depth : ℕ) := (position (trial,root,tier,some (side,steinerHeightNodePrefix node (depth+1)))).val
  change base::edges.map address = (position (trial,root,tier,none)).val::(List.range node.val.length).map exactPosition
  have gate : base = (position (trial,root,tier,none)).val := steinerForestTierSeedBase_eq G h trial root tier
  rw [← gate]
  congr 1
  apply List.ext_getElem?
  intro depth
  simp only [List.getElem?_map]
  by_cases fits : depth < node.val.length
  · rw [steinerForestAncestorAddresses_getElem? root side node depth fits,List.getElem?_range fits,Option.map_some,Option.map_some]
    exact congrArg some (steinerForestAncestorSeedAddress_eq G h trial root tier side (steinerHeightNodePrefix node (depth+1)))
  · have e : edges.length ≤ depth := (steinerForestAncestorAddresses_length root side node).le.trans (Nat.le_of_not_gt fits)
    have r : (List.range node.val.length).length ≤ depth := by simpa only [List.length_range] using Nat.le_of_not_gt fits
    rw [List.getElem?_eq_none e,List.getElem?_eq_none r]
    rfl

theorem steinerForestTierSeedPositions_valid {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) {index : ℕ}
    (member : index ∈ steinerForestTierSeedPositions h G trial root tier side node) :
    index < Fintype.card (EarlySeedCoordinate G h) := by
  rw [steinerForestTierSeedPositions_eq] at member
  rcases List.mem_cons.mp member with same | others
  · rw [same]
    exact Fin.isLt _
  · obtain ⟨depth,_,same⟩ := List.mem_map.mp others
    rw [← same]
    exact Fin.isLt _

/-- Mapping the history-rank scan’s output gives the nonroot seed positions. -/
theorem steinerForestTierSeedPositions_ranks {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let base := steinerForestTierSeedBase n h ((forestScale G h).log2+1) trial.val root.val tier.val
    steinerForestTierSeedPositions h G trial root tier side node =
      base::(steinerHistoryPrefixRanks n h (node.val.map Fin.val)).map (steinerForestAncestorSeedAddress n h base side) := by
  rw [steinerForestTierSeedPositions]
  dsimp only
  rw [steinerHistoryPrefixRanks_eq_addresses root side node,List.map_map]
  rfl

/-- Install the first returned word as the gate and match the remaining words to their copied edges. -/
def steinerForestRankedTierInputFromLookups {n : ℕ} (h : ℕ) (G : Arcs (Fin n)) (root : Fin n)
    (tier : Fin ((forestScale G h).log2+1)) (side : Bool) (node : HeightNode (Fin n) h)
    (draws : List (List Bool)) : SteinerForestRankedTierInput :=
  let edges := steinerForestAncestorAddresses root side node
  let rows := List.zipWith (fun edge draw => ⟨edge.row,edge.column,draw⟩) edges draws.tail
  ⟨(forestScale G h).log2+1,tier.val,tier.val+1,draws.headD [],rows⟩

private theorem tierLookupZipMap {A B C : Type*} (join : A → B → C) (value : A → B) (xs : List A) :
    List.zipWith join xs (xs.map value) = xs.map (fun x => join x (value x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]

/-- Pairing the ordered replies with their copied edges gives the complete fixed-width tier packet. -/
theorem steinerForestRankedTierInputFromLookups_eq {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (cells : List (List Bool)) :
    steinerForestRankedTierInputFromLookups h G root tier side node
      (steinerSeedLowCellLookupWords cells (steinerForestTierSeedPositions h G trial root tier side node)) =
      steinerForestRankedTierInputFromCells h G trial root tier side node cells := by
  simp only [steinerForestRankedTierInputFromLookups,steinerSeedLowCellLookupWords,steinerForestTierSeedPositions,
    List.map_cons,List.tail_cons,List.headD_cons,List.map_map,Function.comp_def,tierLookupZipMap,steinerForestRankedTierInputFromCells]

/-- The wire format contains one low-first word and an empty draw field per reply. -/
def encodeSteinerSeedLowCellLookupReplies (words : List (List Bool)) : List SteinerSeedLowCellLookupSymbol :=
  (encodeSteinerUnaryForestHistoryBitScanRows (words.map fun word => (word,[]))).map fun
    | .inl marker => .inl marker
    | .inr bit => .inr (steinerGraphSeedWordSymbol bit)

theorem steinerSeedLowCellLookupAnswer_replyPrefix (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (positions : List ℕ) : steinerSeedLowCellLookupAnswer cells suffix positions =
      encodeSteinerSeedLowCellLookupReplies (steinerSeedLowCellLookupWords cells positions)++
        Sum.inr steinerGraphSeedEarlyDivider::suffix.map Sum.inr := rfl

/-- A successful original decoder yields the complete ordered tier replies before the retained suffix. -/
theorem steinerUnaryGraphSeedLowCellLookupAnswer_tierReplies {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) :
    let G := graph.toFinset
    let coordinates := finSteinerEarlyCoordinateIndexWithWordWork G h ((forestScale G h).log2+1) rfl
    let decoder := decodeCompleteSteinerSeed G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) (List.ofFn seed)
    let positions := steinerForestTierSeedPositions h G trial root tier side node
    ∀ decoded, decoder = some decoded →
      let fields := completeSteinerSeedFieldLists G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) decoded
      let replies := steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions
      (∃ suffix : List SteinerGraphSeedStartSymbol,
        steinerUnaryGraphSeedLowCellLookupAnswer h graph (List.ofFn seed++tail) positions =
          encodeSteinerSeedLowCellLookupReplies replies++Sum.inr steinerGraphSeedEarlyDivider::suffix.map Sum.inr) ∧
      replies.length = node.val.length+1 ∧
      steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInputFromLookups h G root tier side node replies) =
        steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInput h graph root side node tier (decoded.1.1 trial root tier)) := by
  intro G coordinates decoder positions decoded accepted
  let fields := completeSteinerSeedFieldLists G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) decoded
  have read := steinerUnaryGraphSeedLowCellLookupAnswer_source h graph coordinates (finSteinerVertexIndex n) (steinerArcIndex G) seed tail positions
  change steinerUnaryGraphSeedLowCellLookupAnswer h graph (List.ofFn seed++tail) positions = (decoder.map _).getD _ at read
  rw [accepted,Option.map_some,Option.getD_some] at read
  refine ⟨?_,?_,?_⟩
  · rw [read]
    change ∃ suffix : List SteinerGraphSeedStartSymbol,
      steinerGraphSeedLowCellLookupFieldAnswer fields tail positions =
        encodeSteinerSeedLowCellLookupReplies (steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions)++
          Sum.inr steinerGraphSeedEarlyDivider::suffix.map Sum.inr
    unfold steinerGraphSeedLowCellLookupFieldAnswer
    exact ⟨_,steinerSeedLowCellLookupAnswer_replyPrefix _ _ _⟩
  · change (steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions).length = _
    simp only [steinerSeedLowCellLookupWords,List.length_map,positions,steinerForestTierSeedPositions_length]
  · change steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInputFromLookups h G root tier side node
      (steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions)) = _
    rw [show positions = steinerForestTierSeedPositions h G trial root tier side node from rfl,steinerForestRankedTierInputFromLookups_eq]
    have correct := steinerUnaryForestRankedTierAnswer_decodedCells h graph arrivals trial root tier side node (List.ofFn seed)
    have projection := steinerGraphSeedFieldsOfTape_source h graph coordinates (finSteinerVertexIndex n) (steinerArcIndex G) (List.ofFn seed)
    change decoder.map _ = _ at projection
    rw [accepted,Option.map_some] at projection
    change (steinerGraphSeedFieldsOfTape h graph (List.ofFn seed)).map _ = decoder.map _ at correct
    rw [← projection,accepted] at correct
    simp only [Option.map_some,Option.some.injEq] at correct
    exact correct

end OnlineReachabilityPreservers
