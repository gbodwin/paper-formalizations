import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.List

/-! After sorting, track the sum of squares strictly before the current
entry and the sum of weights from that entry onward. This avoids a
fresh mass sum at every candidate threshold. -/
namespace DirectedFlowCutGap.SortedClippedQuadraticTest

open scoped BigOperators NNRat

private def fits (W U : ℚ≥0) (a : ℕ) (weights : List ℚ≥0) (t : ℚ≥0) : Bool :=
  decide (U + t ≤ W + 2 * (a : ℚ≥0) * (weights.map (fun q => q * min t q)).sum)

private def scan (W U : ℚ≥0) (a : ℕ) : List ℚ≥0 → ℚ≥0 → ℚ≥0 → ℕ → Bool × ℕ
  | [], _, _, seen => (false, seen)
  | t :: rest, squares, remaining, seen =>
    if U + t ≤ W + 2 * (a : ℚ≥0) * (squares + t * remaining) then (true, seen + 1)
    else scan W U a rest (squares + t*t) (remaining - t) (seen + 1)

private theorem scan_checks_le (W U : ℚ≥0) (a : ℕ) (weights : List ℚ≥0)
    (squares remaining : ℚ≥0) (seen : ℕ) :
    (scan W U a weights squares remaining seen).2 ≤ seen + weights.length := by
  induction weights generalizing squares remaining seen with
  | nil => exact Nat.le_refl _
  | cons t rest ih =>
    unfold scan
    split
    · simp
    · have bound := ih (squares + t*t) (remaining - t) (seen + 1)
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using bound

private theorem mass_eq (before after : List ℚ≥0) (t : ℚ≥0)
    (past : ∀ q ∈ before, q ≤ t) (future : ∀ q ∈ after, t ≤ q) :
    ((before ++ t :: after).map (fun q => q * min t q)).sum =
      (before.map (fun q => q*q)).sum + t * (t :: after).sum := by
  have left : before.map (fun q => q * min t q) = before.map (fun q => q*q) := by
    apply List.map_congr_left
    intro q member
    rw [min_eq_right (past q member)]
  have right : (t :: after).map (fun q => q * min t q) = (t :: after).map (fun q => t*q) := by
    apply List.map_congr_left
    intro q member
    have below : t ≤ q := by
      rcases List.mem_cons.mp member with rfl | rest
      · exact le_rfl
      · exact future q rest
    rw [min_eq_left below,mul_comm]
  rw [List.map_append,List.sum_append,left,right]
  simpa using congrArg ((before.map (fun q => q*q)).sum + ·)
    (List.sum_map_mul_left (t :: after) id t)

private theorem scan_eq (W U : ℚ≥0) (a : ℕ) (before after : List ℚ≥0)
    (ordered : (before ++ after).Pairwise (· ≤ ·)) (seen : ℕ) :
    (scan W U a after (before.map (fun q => q*q)).sum after.sum seen).1 =
      after.any (fits W U a (before ++ after)) := by
  induction after generalizing before seen with
  | nil => rfl
  | cons t tail ih =>
    have segments := List.pairwise_append.mp ordered
    have past (q : ℚ≥0) (member : q ∈ before) : q ≤ t :=
      segments.2.2 q member t (List.mem_cons_self)
    have future := (List.pairwise_cons.mp segments.2.1).1
    have next : ((before ++ [t]) ++ tail).Pairwise (· ≤ ·) := by
      simpa only [List.append_assoc,List.singleton_append] using ordered
    have tailMass : (t :: tail).sum - t = tail.sum := by
      rw [List.sum_cons,add_tsub_cancel_left]
    have squares : (before.map (fun q => q*q)).sum + t*t =
        ((before ++ [t]).map (fun q => q*q)).sum := by
      simp [List.map_append,List.sum_append]
    rw [scan,List.any_cons,tailMass,squares]
    unfold fits
    rw [← mass_eq before tail t past future]
    split
    · rename_i yes
      simp only [yes,decide_true,Bool.true_or]
    · rename_i no
      simp only [no,decide_false,Bool.false_or]
      have recurse := ih _ next (seen + 1)
      rw [List.append_assoc,List.singleton_append] at recurse
      unfold fits at recurse
      exact recurse

/-- Try the weights of retained arcs as clipping thresholds. -/
def direct {ι : Type} [DecidableEq ι] (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) : Bool :=
  let U := ∑ e ∈ K, q e
  decide (U ≤ W ∨ ∃ t ∈ K, U + q t ≤ W + 2 * (a : ℚ≥0) *
    (∑ e ∈ K, q e * min (q t) (q e)))

/-- Count the threshold comparisons of the post-sort scan. -/
def checkedTest {ι : Type} (K : Finset ι) (q : ι → ℚ≥0) (W : ℚ≥0) (a : ℕ) : Bool × ℕ :=
  let U := ∑ e ∈ K, q e
  if U ≤ W then (true, 0)
  else scan W U a ((K.val.map q).sort (· ≤ ·)) 0 U 0

def test {ι : Type} (K : Finset ι) (q : ι → ℚ≥0) (W : ℚ≥0) (a : ℕ) : Bool :=
  (checkedTest K q W a).1

theorem checks_le_card {ι : Type} (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) : (checkedTest K q W a).2 ≤ K.card := by
  unfold checkedTest
  dsimp only
  split
  · exact Nat.zero_le _
  · simpa using
      scan_checks_le W (∑ e ∈ K, q e) a ((K.val.map q).sort (· ≤ ·)) 0 (∑ e ∈ K, q e) 0

theorem test_eq {ι : Type} [DecidableEq ι] (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) :
    test K q W a = direct K q W a := by
  let sorted := (K.val.map q).sort (· ≤ ·)
  let U := ∑ e ∈ K, q e
  have sortedValues : (sorted : Multiset ℚ≥0) = K.val.map q :=
    Multiset.sort_eq _ _
  have ordered : sorted.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have sortedTotal : sorted.sum = U := by
    rw [← Multiset.sum_coe,sortedValues]
    rfl
  have scanStep : (scan W U a sorted 0 U 0).1 = sorted.any (fits W U a sorted) := by
    have witness := scan_eq W U a [] sorted (by simpa using ordered) 0
    simpa only [List.map_nil,List.sum_nil,List.nil_append,sortedTotal] using witness
  have fixedMass (t : ℚ≥0) :
      (sorted.map (fun x => x * min t x)).sum = ∑ e ∈ K, q e * min t (q e) := by
    rw [← Multiset.sum_coe,← Multiset.map_coe,sortedValues,Multiset.map_map]
    rfl
  have member (t : ℚ≥0) : t ∈ sorted ↔ ∃ e ∈ K, q e = t := by
    rw [← Multiset.mem_coe,sortedValues,Multiset.mem_map]
    rfl
  have testPlan : test K q W a =
      if U ≤ W then true else sorted.any (fits W U a sorted) := by
    change (if U ≤ W then (true, 0) else scan W U a sorted 0 U 0).1 = _
    split
    · rfl
    · exact scanStep
  rw [testPlan]
  apply Bool.eq_iff_iff.mpr
  rw [direct,decide_eq_true_eq]
  change ((if U ≤ W then true else sorted.any (fits W U a sorted)) = true) ↔
    U ≤ W ∨ ∃ e ∈ K, U + q e ≤ W + 2 * (a : ℚ≥0) *
      (∑ x ∈ K, q x * min (q e) (q x))
  by_cases within : U ≤ W
  · rw [ite_eq_left within]
    exact iff_of_true rfl (Or.inl within)
  · rw [ite_eq_right within, List.any_eq_true, or_iff_right within]
    simp only [fits, decide_eq_true_eq, fixedMass]
    constructor
    · rintro ⟨t,present,comparison⟩
      obtain ⟨e,inSet,rfl⟩ := (member t).mp present
      exact ⟨e,inSet,comparison⟩
    · rintro ⟨e,present,comparison⟩
      exact ⟨q e,(member (q e)).mpr ⟨e,present,rfl⟩,comparison⟩

end DirectedFlowCutGap.SortedClippedQuadraticTest
