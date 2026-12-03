import DirectedFlowCutGap.SurplusExcess
import Mathlib.Data.List.Sort

/-! The best ceiling allowance is the sum of the largest allowed number of
weights. Reading one order statistic suffices after sorting. -/
namespace DirectedFlowCutGap.OptimalQuotaCeiling

open scoped NNRat

def reserve (count : Nat) (weights : List ℚ≥0) (ceiling : ℚ≥0) : ℚ≥0 :=
  (count : ℚ≥0)*ceiling + (weights.map (fun w => w - ceiling)).sum

def ordered (weights : List ℚ≥0) : List ℚ≥0 := weights.mergeSort (fun a b => decide (b ≤ a))

def largest (count : Nat) (weights : List ℚ≥0) : ℚ≥0 := ((ordered weights).take count).sum

def ceiling (count : Nat) (weights : List ℚ≥0) : ℚ≥0 := (ordered weights)[count]?.getD 0

private theorem take_bound (weights : List ℚ≥0) (count : Nat) (t : ℚ≥0) :
    (weights.take count).sum ≤ reserve count weights t := by
  induction weights generalizing count with
  | nil => simp [reserve]
  | cons h rest ih =>
    cases count with
    | zero => simp [reserve]
    | succ count =>
      change h+(rest.take count).sum ≤ ((count+1 : Nat) : ℚ≥0)*t + ((h-t)+(rest.map fun w => w-t).sum)
      calc
        _ ≤ (t+(h-t))+reserve count rest t := add_le_add le_add_tsub (ih count)
        _ = _ := by unfold reserve; push_cast; ring

private theorem ceiling_below_head (rest : List ℚ≥0) (head : ℚ≥0) (count : Nat)
    (below : ∀ item ∈ rest, item ≤ head) : rest[count]?.getD 0 ≤ head := by
  cases got : rest[count]? with
  | none => simp
  | some item =>
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp got
    exact below item (eq ▸ List.getElem_mem inside)

private theorem sorted_reserve (weights : List ℚ≥0) (count : Nat)
    (sorted : weights.Pairwise (fun a b => b ≤ a)) :
    reserve count weights (weights[count]?.getD 0) = (weights.take count).sum := by
  induction weights generalizing count with
  | nil => simp [reserve]
  | cons head rest ih =>
    obtain ⟨below,tailSorted⟩ := List.pairwise_cons.mp sorted
    cases count with
    | zero =>
      have zeros : (rest.map (fun w => w-head)).sum = 0 := by
        apply List.sum_eq_zero
        intro q present
        obtain ⟨w, inside, rfl⟩ := List.mem_map.mp present
        exact tsub_eq_zero_of_le (below w inside)
      simp [reserve, zeros]
    | succ count =>
      let t := rest[count]?.getD 0
      have ht : t ≤ head := ceiling_below_head rest head count below
      have remainder := ih count tailSorted
      change ((count+1 : Nat) : ℚ≥0)*t+((head-t)+(rest.map fun w => w-t).sum) = head+(rest.take count).sum
      calc
        _ = ((head-t)+t)+reserve count rest t := by unfold reserve; push_cast; ring
        _ = _ := by rw [tsub_add_cancel_of_le ht,remainder]

private theorem perm_reserve {weights other : List ℚ≥0} (same : weights.Perm other) (count : Nat) (t : ℚ≥0) :
    reserve count weights t = reserve count other t := by
  unfold reserve
  rw [(same.map (fun w => w-t)).sum_eq]

theorem reserve_min (weights : List ℚ≥0) (count : Nat) :
    reserve count weights (ceiling count weights) = largest count weights := by
  have reorder : (ordered weights).Perm weights := List.mergeSort_perm _ _
  have sorted : (ordered weights).Pairwise (fun a b => b ≤ a) := by
    unfold ordered
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort' (fun a b : ℚ≥0 => b ≤ a) weights
  rw [← perm_reserve reorder]
  exact sorted_reserve _ count sorted

theorem largest_le_reserve (weights : List ℚ≥0) (count : Nat) (t : ℚ≥0) :
    largest count weights ≤ reserve count weights t := by
  have reorder : (ordered weights).Perm weights := List.mergeSort_perm _ _
  exact (take_bound _ count t).trans_eq (perm_reserve reorder count t)

theorem exists_ceiling_iff (weights : List ℚ≥0) (count : Nat) (cap : ℚ≥0) :
    (∃ t, reserve count weights t ≤ cap) ↔ largest count weights ≤ cap := by
  refine ⟨?_, fun bound => ⟨ceiling count weights,(reserve_min weights count).le.trans bound⟩⟩
  rintro ⟨t,bound⟩
  exact (largest_le_reserve _ _ _).trans bound

end DirectedFlowCutGap.OptimalQuotaCeiling
