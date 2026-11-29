import OnlineReachabilityPreservers.SteinerForestHistoryWidths
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCapacityReadMachine

/-! Scan the history in increasing depth using the exact capacity and draw words. -/

namespace OnlineReachabilityPreservers

open Finset

/-- The current minimum and the conjunction of every completed draw test. -/
def steinerForestHistoryBitScan (sampleTier tier : ℕ) (state : ℕ × Bool) (rows : List (List Bool × List Bool)) : ℕ × Bool :=
  rows.foldl (fun carry words =>
    let next := steinerForestHistoryWidthStep sampleTier tier carry.1
      (binaryWordValue words.1).size (binaryWordValue words.2).size
    (next.1,carry.2 && next.2)) state

theorem steinerForestHistoryBitScan_nil (sampleTier tier : ℕ) (state : ℕ × Bool) :
    steinerForestHistoryBitScan sampleTier tier state [] = state := rfl

/-- Scanning two consecutive lists carries the state between them. -/
theorem steinerForestHistoryBitScan_append (sampleTier tier : ℕ) (state : ℕ × Bool)
    (first second : List (List Bool × List Bool)) :
    steinerForestHistoryBitScan sampleTier tier state (first++second) =
      steinerForestHistoryBitScan sampleTier tier (steinerForestHistoryBitScan sampleTier tier state first) second := by
  unfold steinerForestHistoryBitScan
  rw [List.foldl_append]

/-- The carried capacity code can only decrease during the scan. -/
theorem steinerForestHistoryBitScan_code_le (sampleTier tier : ℕ) (state : ℕ × Bool)
    (rows : List (List Bool × List Bool)) : (steinerForestHistoryBitScan sampleTier tier state rows).1 ≤ state.1 := by
  induction rows generalizing state with
  | nil => exact le_rfl
  | cons pair rows ih =>
    let next := steinerForestHistoryWidthStep sampleTier tier state.1 (binaryWordValue pair.1).size (binaryWordValue pair.2).size
    change (steinerForestHistoryBitScan sampleTier tier (next.1,state.2 && next.2) rows).1 ≤ state.1
    exact (ih _).trans (min_le_left ..)

/-- The prefix of the supplied history, still within the same height bound. -/
def steinerHeightNodePrefix {V : Type*} {h : ℕ} (node : HeightNode V h) (length : ℕ) : HeightNode V h :=
  ⟨node.val.take length,by
    rw [List.length_take]
    exact (min_le_right _ _).trans node.property⟩

/-- The capacity and draw words at depths one through the supplied node's depth. -/
def steinerForestHistoryBitRows {V : Type*} {h : ℕ} (node : HeightNode V h)
    (capacity draw : HeightNode V h → List Bool) : List (List Bool × List Bool) :=
  (List.range node.val.length).map fun index =>
    let point := steinerHeightNodePrefix node (index+1)
    (capacity point,draw point)

theorem steinerForestHistoryBitRows_length {V : Type*} {h : ℕ} (node : HeightNode V h)
    (capacity draw : HeightNode V h → List Bool) :
    (steinerForestHistoryBitRows node capacity draw).length = node.val.length := by
  simp only [steinerForestHistoryBitRows,List.length_map,List.length_range]

/-- The last row is the current node's word pair. Every earlier row is a parent row. -/
theorem steinerForestHistoryBitRows_parent {V : Type*} {h : ℕ} (node : HeightNode V h)
    (nonroot : node ≠ heightRoot) (capacity draw : HeightNode V h → List Bool) :
    steinerForestHistoryBitRows node capacity draw =
      steinerForestHistoryBitRows (heightParent node) capacity draw++[(capacity node,draw node)] := by
  let parent := heightParent node
  have lengthParent : parent.val.length = node.val.length-1 := by
    change node.val.dropLast.length = _
    exact List.length_dropLast
  have nonempty : 0 < node.val.length :=
    List.length_pos_of_ne_nil (fun empty => nonroot (Subtype.ext empty))
  have length : node.val.length = parent.val.length+1 := by omega
  have range : List.range node.val.length = List.range parent.val.length++[parent.val.length] := by
    rw [length,List.range_succ]
  have prior (index : ℕ) (early : index < parent.val.length) :
      steinerHeightNodePrefix node (index+1) = steinerHeightNodePrefix parent (index+1) := by
    apply Subtype.ext
    change node.val.take (index+1) = (node.val.dropLast).take (index+1)
    rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)]
  have last : steinerHeightNodePrefix node (parent.val.length+1) = node := by
    apply Subtype.ext
    change node.val.take (parent.val.length+1) = node.val
    rw [← length,List.take_length]
  have earlierRows :
      (List.range parent.val.length).map (fun i => (capacity (steinerHeightNodePrefix node (i+1)),draw (steinerHeightNodePrefix node (i+1)))) =
      (List.range parent.val.length).map (fun i => (capacity (steinerHeightNodePrefix parent (i+1)),draw (steinerHeightNodePrefix parent (i+1)))) := by
    apply List.map_congr_left
    intro index member
    rw [prior index (List.mem_range.mp member)]
  unfold steinerForestHistoryBitRows
  change (List.range node.val.length).map _ = (List.range parent.val.length).map _++_
  rw [range,List.map_append,earlierRows]
  simp only [List.map_cons,List.map_nil,last]
  rfl

section Correspondence

variable {V : Type*} [LinearOrder V] [Fintype V] {h : ℕ}

private theorem forestLegSelected_at_root (G : Arcs V)
    (charges : ForestNetworkVertex V h × ForestNetworkVertex V h → ℕ) (scale : ℕ)
    (root : V) (tier : Fin (scale.log2+1)) (sample : ForestRootSample V h scale) (side : Bool) :
    forestLegSelected G charges scale root tier sample side heightRoot := by
  intro ancestor member
  have here : ancestor = heightRoot :=
    Subtype.ext (List.prefix_nil.mp (mem_historyAncestors.mp member))
  subst ancestor
  rw [historyCutoff]
  split
  · exact (sample.2 side heightRoot).isLt
  · contradiction

/-- A forward scan of the exact words gives both the final ancestor code
and the original forest-leg decision. -/
theorem steinerForestHistoryBitScan_refines (G : Arcs V)
    (charges : ForestNetworkVertex V h × ForestNetworkVertex V h → ℕ)
    (scale : ℕ) (positive : 0 < scale) (root : V) (tier : Fin (scale.log2+1))
    (sample : ForestRootSample V h scale) (side : Bool) (node : HeightNode V h)
    (capacity draw : HeightNode V h → List Bool)
    (units : ∀ v ≠ heightRoot, binaryWordValue (capacity v) = min (forestLegUnits G charges scale root side v) scale)
    (coins : ∀ v ≠ heightRoot, binaryWordValue (draw v) = (sample.2 side v).val) :
    let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
    steinerForestHistoryBitScan (scale.log2+1) tier.val (tier.val+1,true) (steinerForestHistoryBitRows node capacity draw) =
      (steinerHistoryCapacityWidth tier.val clipped node,decide (forestLegSelected G charges scale root tier sample side node)) := by
  let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
  let exponent := scale.log2+1
  have fit : tier.val ≤ exponent := tier.isLt.le
  have scan (depth : ℕ) : ∀ v : HeightNode V h, v.val.length = depth →
      steinerForestHistoryBitScan exponent tier.val (tier.val+1,true) (steinerForestHistoryBitRows v capacity draw) =
        (steinerHistoryCapacityWidth tier.val clipped v,decide (forestLegSelected G charges scale root tier sample side v)) := by
    induction depth using Nat.strong_induction_on with
    | _ depth ih =>
      intro v length
      by_cases atRoot : v = heightRoot
      · subst v
        change steinerForestHistoryBitScan exponent tier.val (tier.val+1,true) [] = _
        rw [steinerForestHistoryBitScan_nil,steinerHistoryCapacityWidth_root,
          decide_eq_true (forestLegSelected_at_root G charges scale root tier sample side)]
      · have nonempty : 0 < v.val.length := List.length_pos_of_ne_nil (fun empty => atRoot (Subtype.ext empty))
        have shorter : (heightParent v).val.length < depth := by
          change v.val.dropLast.length < depth
          rw [List.length_dropLast,← length]
          omega
        have previous := ih _ shorter (heightParent v) rfl
        rw [steinerForestHistoryBitRows_parent v atRoot,steinerForestHistoryBitScan_append,previous]
        have cap : binaryWordValue (capacity v) = clipped v := units v atRoot
        have drawValue := coins v atRoot
        have step := steinerForestHistoryWidthStep_spec exponent tier.val fit clipped v atRoot (sample.2 side v).val
        unfold steinerForestHistoryBitScan
        simp only [List.foldl_cons,List.foldl_nil,cap,drawValue]
        apply Prod.ext
        · exact step.1
        · apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          exact (forestLegSelected_parent_iff_historyWidthStep G charges scale positive root tier sample side v atRoot).symm
  exact scan _ node rfl

end Correspondence

/-- Use the actual selected capacity word at the canonical rank of a copied leg. -/
def steinerForestOriginalLegCapacityWord {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) : List Bool :=
  let labels := steinerForestNetworkIndex n h
  let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy (heightForestLegArc root side node))
  (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals key.1.val key.2.val).tail.filterMap id

/-- The actual capacity word has the value used by the original fractional run, clipped at scale. -/
theorem steinerForestOriginalLegCapacityWord_value {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    let G := graph.toFinset
    let scale := forestScale G h
    binaryWordValue (steinerForestOriginalLegCapacityWord h graph arrivals root side node) =
      min (forestLegUnits G (forestFractionalRun G h arrivals).1 scale root side node) scale := by
  let labels := steinerForestNetworkIndex n h
  let edge := heightForestLegArc root side node
  let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
  obtain ⟨word,read,value⟩ := steinerUnaryForestOriginalCapacityReadAnswer_copied h graph arrivals edge
  change steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals key.1.val key.2.val = none::word.map some at read
  change binaryWordValue ((steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals key.1.val key.2.val).tail.filterMap id) = _
  rw [read]
  simp only [List.tail_cons,List.filterMap_map,Function.comp_def,id_eq,List.filterMap_some]
  exact value

/-- Scan the actual original-trace words in history order with the supplied draw values. -/
def steinerForestOriginalHistoryBitScan {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) : ℕ × Bool :=
  let exponent := (forestScale graph.toFinset h).log2+1
  steinerForestHistoryBitScan exponent tier.val (tier.val+1,true)
    (steinerForestHistoryBitRows node (steinerForestOriginalLegCapacityWord h graph arrivals root side)
      (fun v => (sample.2 side v).val.bits))

theorem steinerForestOriginalHistoryBitScan_refines {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) :
    let G := graph.toFinset
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
    steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample =
      (steinerHistoryCapacityWidth tier.val clipped node,decide (forestLegSelected G charges scale root tier sample side node)) :=
  steinerForestHistoryBitScan_refines graph.toFinset (forestFractionalRun graph.toFinset h arrivals).1
    (forestScale graph.toFinset h) (forestScale_pos graph.toFinset h) root tier sample side node
    (steinerForestOriginalLegCapacityWord h graph arrivals root side) (fun v => (sample.2 side v).val.bits)
    (fun v _ => steinerForestOriginalLegCapacityWord_value h graph arrivals root side v)
    (fun v _ => steinerUnaryBinaryWord_value (sample.2 side v).val)

/-- Including the independent root activation gives the exact tier selection decision. -/
theorem steinerForestOriginalHistoryBitScan_activated {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) :
    let G := graph.toFinset
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    (decide (sample.1.val.size ≤ tier.val) && (steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample).2) =
      decide (sample.1.val < 2^tier.val ∧ forestLegSelected G charges scale root tier sample side node) := by
  have exact := steinerForestOriginalHistoryBitScan_refines h graph arrivals root side node tier sample
  dsimp only at exact ⊢
  rw [exact]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,steinerForestRootWidthAccept_iff]

end OnlineReachabilityPreservers
