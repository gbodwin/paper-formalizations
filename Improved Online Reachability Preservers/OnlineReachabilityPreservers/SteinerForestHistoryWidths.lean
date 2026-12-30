import Mathlib.Data.Nat.Size
import OnlineReachabilityPreservers.SteinerBinaryWeightedUnitsWork

/-! Express the original dyadic history decisions by significant bit lengths. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A zero capacity has code zero. Positive capacity at power k has code k+1. -/
def steinerDyadicWidthValue : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k

/-- Clamp the significant bit length of an integer capacity to the tier. -/
def steinerDyadicCapacityWidth (tier unitWidth : ℕ) : ℕ :=
  if unitWidth = 0 then 0 else min tier unitWidth+1

private theorem steinerDyadicWidthValue_mono : Monotone steinerDyadicWidthValue := by
  intro a b order
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_succ_le_succ order)

private theorem steinerNatSize_eq_log (value : ℕ) (positive : value ≠ 0) : value.size = value.log2+1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr Nat.lt_log2_self
  · by_contra! below
    have small : value.size ≤ value.log2 := by omega
    exact (not_lt_of_ge (Nat.log2_self_le positive)) (Nat.size_le.mp small)

/-- Decoding the capped width gives the paper's dyadic capacity, including zero. -/
theorem steinerDyadicCapacityWidth_value (tier units : ℕ) :
    steinerDyadicWidthValue (steinerDyadicCapacityWidth tier units.size) = min (2^tier) (dyadicCapacity units) := by
  by_cases zero : units = 0
  · simp [zero,steinerDyadicCapacityWidth,steinerDyadicWidthValue,dyadicCapacity]
  · have width : units.size ≠ 0 := fun empty => zero (Nat.size_eq_zero.mp empty)
    simp only [steinerDyadicCapacityWidth,width,ite_false,steinerDyadicWidthValue,dyadicCapacity,zero]
    rw [steinerNatSize_eq_log units zero]
    by_cases below : tier ≤ units.log2+1
    · rw [min_eq_left below,min_eq_left (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) below)]
    · have above := (Nat.lt_of_not_ge below).le
      rw [min_eq_right above,min_eq_right (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) above)]

/-- A positive child code succeeds when the seed width plus the parent code
fits within the sample exponent plus the child code. -/
def steinerDyadicWidthAccept (sampleTier parent child seedWidth : ℕ) : Bool :=
  decide (child ≠ 0 ∧ seedWidth+parent ≤ sampleTier+child)

/-- The width comparison is the exact original integer cutoff test. -/
theorem steinerDyadicWidthAccept_iff (sampleTier parent child sample : ℕ)
    (order : child ≤ parent) (fits : parent ≤ sampleTier+1) :
    steinerDyadicWidthAccept sampleTier parent child sample.size = true ↔
      sample < 2^sampleTier*steinerDyadicWidthValue child/steinerDyadicWidthValue parent := by
  cases child with
  | zero => simp [steinerDyadicWidthAccept,steinerDyadicWidthValue]
  | succ child =>
    cases parent with
    | zero => omega
    | succ parent =>
      have enough : parent ≤ sampleTier+child := by omega
      have cutoff : 2^sampleTier*steinerDyadicWidthValue (child+1)/steinerDyadicWidthValue (parent+1) =
          2^(sampleTier+child-parent) := calc
        _ = (2:ℕ)^(sampleTier+child)/2^parent := by rw [pow_add]; rfl
        _ = (2:ℕ)^((sampleTier+child-parent)+parent)/2^parent :=
          congrArg (fun e => (2:ℕ)^e/2^parent) (Nat.sub_add_cancel enough).symm
        _ = _ := by
          rw [pow_add,Nat.mul_div_cancel _ (by positivity : 0 < (2:ℕ)^parent)]
      rw [cutoff,← Nat.size_le]
      simp only [steinerDyadicWidthAccept,Nat.succ_ne_zero,ne_eq,not_false_eq_true,true_and,decide_eq_true_eq]
      omega

/-- Update the running ancestor minimum and test the current sample. -/
def steinerForestHistoryWidthStep (sampleTier tier parent unitWidth seedWidth : ℕ) : ℕ × Bool :=
  let child := min parent (steinerDyadicCapacityWidth tier unitWidth)
  (child,steinerDyadicWidthAccept sampleTier parent child seedWidth)

section History

variable {V : Type*} [DecidableEq V] [Fintype V] {h : ℕ}

private theorem steinerWidthAncestors_nonempty (v : HeightNode V h) : (historyAncestors v).Nonempty :=
  ⟨v,mem_historyAncestors.mpr List.prefix_rfl⟩

private def steinerNodeCapacityWidth (tier : ℕ) (units : HeightNode V h → ℕ) (v : HeightNode V h) : ℕ :=
  if v = heightRoot then tier+1 else steinerDyadicCapacityWidth tier (units v).size

/-- The running code for the minimum capacity on an entire ancestor history. -/
def steinerHistoryCapacityWidth (tier : ℕ) (units : HeightNode V h → ℕ) (v : HeightNode V h) : ℕ :=
  (historyAncestors v).inf' (steinerWidthAncestors_nonempty v) (steinerNodeCapacityWidth tier units)

theorem steinerHistoryCapacityWidth_bounded (tier : ℕ) (units : HeightNode V h → ℕ) (v : HeightNode V h) :
    steinerHistoryCapacityWidth tier units v ≤ tier+1 := by
  have root : (heightRoot : HeightNode V h) ∈ historyAncestors v :=
    mem_historyAncestors.mpr List.nil_prefix
  have fits : steinerHistoryCapacityWidth tier units v ≤ steinerNodeCapacityWidth tier units heightRoot :=
    Finset.inf'_le _ root
  simpa [steinerNodeCapacityWidth] using fits

/-- A history starts at the full capacity of its tier. -/
theorem steinerHistoryCapacityWidth_root (tier : ℕ) (units : HeightNode V h → ℕ) :
    steinerHistoryCapacityWidth tier units heightRoot = tier+1 := by
  apply Nat.le_antisymm (steinerHistoryCapacityWidth_bounded tier units heightRoot)
  apply Finset.le_inf'
  intro node member
  have root : node = heightRoot := Subtype.ext (List.prefix_nil.mp (mem_historyAncestors.mp member))
  simp [steinerNodeCapacityWidth,root]

/-- Inserting the next nonroot node exactly updates the running minimum. -/
theorem steinerHistoryCapacityWidth_parent (tier : ℕ) (units : HeightNode V h → ℕ) (v : HeightNode V h)
    (nonroot : v ≠ heightRoot) :
    steinerHistoryCapacityWidth tier units v =
      min (steinerHistoryCapacityWidth tier units (heightParent v)) (steinerDyadicCapacityWidth tier (units v).size) := by
  unfold steinerHistoryCapacityWidth
  have ancestors := Finset.inf'_congr (steinerWidthAncestors_nonempty v) (historyAncestors_parent v)
    (f := steinerNodeCapacityWidth tier units) (g := steinerNodeCapacityWidth tier units) (fun _ _ => rfl)
  rw [ancestors,Finset.inf'_insert (steinerWidthAncestors_nonempty (heightParent v)) (steinerNodeCapacityWidth tier units)]
  change min (steinerNodeCapacityWidth tier units v) _ = _
  simp [steinerNodeCapacityWidth,nonroot,min_comm]

/-- Decode the history minimum to the original ancestor capacity. -/
theorem steinerHistoryCapacityWidth_value (tier : ℕ) (units : HeightNode V h → ℕ) (v : HeightNode V h) :
    steinerDyadicWidthValue (steinerHistoryCapacityWidth tier units v) = historyCapacityUnits tier units v := by
  unfold steinerHistoryCapacityWidth historyCapacityUnits
  rw [Finset.apply_inf'_eq_inf'_comp _ _ steinerDyadicWidthValue_mono.map_inf]
  congr 1
  funext node
  by_cases root : node = heightRoot
  · simp [steinerNodeCapacityWidth,rootCappedCapacity,root,steinerDyadicWidthValue]
  · simp [steinerNodeCapacityWidth,rootCappedCapacity,root,steinerDyadicCapacityWidth_value]

/-- For a nonroot history, the update and the seed comparison both refine the original recurrence. -/
theorem steinerForestHistoryWidthStep_spec (sampleTier tier : ℕ) (tierFits : tier ≤ sampleTier)
    (units : HeightNode V h → ℕ) (v : HeightNode V h) (nonroot : v ≠ heightRoot) (sample : ℕ) :
    let step := steinerForestHistoryWidthStep sampleTier tier (steinerHistoryCapacityWidth tier units (heightParent v))
      (units v).size sample.size
    step.1 = steinerHistoryCapacityWidth tier units v ∧
      (step.2 = true ↔ sample < historyCutoff sampleTier tier units v) := by
  let parent := steinerHistoryCapacityWidth tier units (heightParent v)
  let child := min parent (steinerDyadicCapacityWidth tier (units v).size)
  have childWidth : child = steinerHistoryCapacityWidth tier units v :=
    (steinerHistoryCapacityWidth_parent tier units v nonroot).symm
  have fits : parent ≤ sampleTier+1 :=
    (steinerHistoryCapacityWidth_bounded tier units (heightParent v)).trans (Nat.succ_le_succ tierFits)
  have gate := steinerDyadicWidthAccept_iff sampleTier parent child sample (min_le_left ..) fits
  rw [childWidth,steinerHistoryCapacityWidth_value,show steinerDyadicWidthValue parent =
    historyCapacityUnits tier units (heightParent v) from steinerHistoryCapacityWidth_value ..] at gate
  change child = _ ∧ (steinerDyadicWidthAccept sampleTier parent child sample.size = true ↔ _)
  refine ⟨childWidth,?_⟩
  rw [childWidth]
  simpa [historyCutoff,nonroot] using gate

end History

/-- Root activation is also an exact comparison of the significant seed width with the tier. -/
theorem steinerForestRootWidthAccept_iff (tier sample : ℕ) : sample.size ≤ tier ↔ sample < 2^tier :=
  Nat.size_le

/-- Clipped native capacity values can feed the width comparisons along the
original forest leg. The root cutoff succeeds for every draw in the sample range. -/
theorem forestLegSelected_iff_historyWidthSteps {V : Type*} [LinearOrder V] [Fintype V] {h : ℕ}
    (G : Arcs V) (charges : ForestNetworkVertex V h × ForestNetworkVertex V h → ℕ)
    (scale : ℕ) (positive : 0 < scale) (root : V) (tier : Fin (scale.log2+1))
    (sample : ForestRootSample V h scale) (side : Bool) (node : HeightNode V h) :
    let units := forestLegUnits G charges scale root side
    let clipped := fun v => min (units v) scale
    forestLegSelected G charges scale root tier sample side node ↔
      ∀ v ∈ historyAncestors node, v ≠ heightRoot →
        (steinerForestHistoryWidthStep (scale.log2+1) tier.val (steinerHistoryCapacityWidth tier.val clipped (heightParent v))
          (clipped v).size (sample.2 side v).val.size).2 = true := by
  let units := forestLegUnits G charges scale root side
  let clipped := fun v => min (units v) scale
  let exponent := scale.log2+1
  have tierSize : tier.val ≤ exponent := tier.isLt.le
  have clipFits : 2^tier.val ≤ scale :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt_succ tier.isLt)).trans
      (Nat.log2_self_le positive.ne')
  have exactClipped (v : HeightNode V h) :
      historyCutoff exponent tier.val clipped v = historyCutoff exponent tier.val units v :=
    historyCutoff_clip_units exponent tier.val scale clipFits units v
  have exactStep (v : HeightNode V h) (nonroot : v ≠ heightRoot) :=
    (steinerForestHistoryWidthStep_spec exponent tier.val tierSize clipped v nonroot (sample.2 side v).val).2
  change (∀ v ∈ historyAncestors node, (sample.2 side v).val < historyCutoff exponent tier.val units v) ↔ _
  constructor
  · intro selected v member nonroot
    exact (exactStep v nonroot).mpr ((exactClipped v).symm ▸ selected v member)
  · intro selected v member
    by_cases atRoot : v = heightRoot
    · rw [historyCutoff]
      split
      · exact (sample.2 side v).isLt
      · contradiction
    · exact exactClipped v ▸ (exactStep v atRoot).mp (selected v member atRoot)

/-- A forward scan of the history carries the previous decision and the
previous ancestor minimum into one new width test. -/
theorem forestLegSelected_parent_iff_historyWidthStep {V : Type*} [LinearOrder V] [Fintype V] {h : ℕ}
    (G : Arcs V) (charges : ForestNetworkVertex V h × ForestNetworkVertex V h → ℕ)
    (scale : ℕ) (positive : 0 < scale) (root : V) (tier : Fin (scale.log2+1))
    (sample : ForestRootSample V h scale) (side : Bool) (node : HeightNode V h) (nonroot : node ≠ heightRoot) :
    let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
    forestLegSelected G charges scale root tier sample side node ↔
      forestLegSelected G charges scale root tier sample side (heightParent node) ∧
      (steinerForestHistoryWidthStep (scale.log2+1) tier.val (steinerHistoryCapacityWidth tier.val clipped (heightParent node))
        (clipped node).size (sample.2 side node).val.size).2 = true := by
  have nodeTest := forestLegSelected_iff_historyWidthSteps G charges scale positive root tier sample side node
  have parentTest := forestLegSelected_iff_historyWidthSteps G charges scale positive root tier sample side (heightParent node)
  dsimp only at nodeTest parentTest ⊢
  rw [nodeTest,parentTest,historyAncestors_parent node]
  constructor
  · intro passes
    exact ⟨fun v member present => passes v (mem_insert_of_mem member) present,
      passes node (mem_insert_self ..) nonroot⟩
  · rintro ⟨parent,step⟩ v member present
    rcases mem_insert.mp member with rfl | earlier
    · exact step
    · exact parent v earlier present

end OnlineReachabilityPreservers
