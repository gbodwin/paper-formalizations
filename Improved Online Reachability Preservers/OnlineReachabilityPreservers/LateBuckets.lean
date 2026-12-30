import OnlineReachabilityPreservers.LateCap
import OnlineReachabilityPreservers.LateSample

/-! Account for each discarded incidence at the scale of its own bucket.
The sum across all buckets costs at most the total branching mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]

omit [LinearOrder I] in
theorem all_weights (paths : I → List V) (b : I) (h : ℕ) :
    (∑ v, (listBranchesThrough paths b h v).card) ≤
      ∑ u ∈ (paths b).toFinset, (occurrences (fun i => (paths i).toFinset) u).card*(h+1) := by
  classical
  let active (w : I × V) := if w.2 ∈ paths b ∧ w.2 ∈ paths w.1
    then listWindowVertices (paths w.1) w.2 h else ∅
  have atVertex (v : V) : listBranchesThrough paths b h v = occurrences active v := by
    ext ⟨i, u⟩
    constructor
    · intro hv
      obtain ⟨hb, hi, hv, after, close⟩ := mem_listBranchesThrough.mp hv
      apply mem_occurrences.mpr
      rw [show active (i, u) = listWindowVertices (paths i) u h by simp [active, hb, hi]]
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr hv, after, close⟩
    · intro hv
      have used := (mem_occurrences (marks := active)).mp hv
      by_cases yes : u ∈ paths b ∧ u ∈ paths i
      · have inWindow : v ∈ listWindowVertices (paths i) u h := by simpa [active, yes] using used
        obtain ⟨present, after, nearby⟩ := mem_filter.mp inWindow
        exact mem_listBranchesThrough.mpr ⟨yes.1, yes.2, List.mem_toFinset.mp present, after, nearby⟩
      · simp [active, yes] at used
  simp only [atVertex, sum_occurrences]
  calc
    _ ≤ ∑ w : I × V, if w.2 ∈ paths b ∧ w.2 ∈ paths w.1 then h+1 else 0 := by
      apply sum_le_sum
      intro w _
      unfold active
      split
      · exact listWindowVertices_card (paths w.1) w.2 h
      · simp
    _ = ∑ u : V, ∑ i : I, if u ∈ paths b ∧ u ∈ paths i then h+1 else 0 := by
      rw [Fintype.sum_prod_type, sum_comm]
    _ = ∑ u : V, if u ∈ paths b then (occurrences (fun i => (paths i).toFinset) u).card*(h+1) else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ paths b
      · simp only [hu, true_and, ite_true]
        rw [← sum_filter]
        simp [occurrences]
      · simp [hu]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext u
      simp

omit [LinearOrder V] [Fintype V] in
theorem dyadic (S : Finset V) (D : V → ℕ) (L : ℕ)
    (covers : ∀ v ∈ S, Nat.log 2 (D v) < L) :
    let B (j : ℕ) := S.filter fun v => 0 < D v ∧ Nat.log 2 (D v) = j
    let M := ∑ j ∈ range L, 2^j * (B j).card
    M ≤ ∑ v ∈ S, D v ∧ (∑ v ∈ S, D v) ≤ 2*M := by
  dsimp only
  let positive := S.filter fun v => 0 < D v
  let part (j : ℕ) := positive.filter fun v => Nat.log 2 (D v) = j
  let upper (j : ℕ) := 2^j * (part j).card
  have splitSum : (∑ v ∈ S, D v) = ∑ j ∈ range L, ∑ v ∈ part j, D v := calc
    _ = ∑ v ∈ positive, D v := by
      dsimp only [positive]
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases hv : 0 < D v
      · simp [hv]
      · simp [Nat.eq_zero_of_not_pos hv]
    _ = _ := (sum_fiberwise_of_maps_to
      (fun v hv => mem_range.mpr (covers v (mem_filter.mp hv).1)) D).symm
  have hpart (j : ℕ) : (∑ v ∈ part j, D v) ≤ 2 * upper j := calc
    _ ≤ ∑ _ ∈ part j, 2*2^j := by
      apply sum_le_sum
      intro v hv
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D v)
      rw [(mem_filter.mp hv).2, Nat.pow_succ, Nat.mul_comm] at h
      exact h.le
    _ = _ := by simp [upper, mul_comm, mul_assoc]
  have bound : (∑ v ∈ S, D v) ≤ 2*∑ j ∈ range L, upper j := by
    rw [splitSum, mul_sum]
    exact sum_le_sum fun j _ => hpart j
  have low : (∑ j ∈ range L, upper j) ≤ ∑ v ∈ S, D v := by
    rw [splitSum]
    apply sum_le_sum
    intro j _
    have eq : upper j = ∑ _ ∈ part j, 2^j := by simp [upper, mul_comm]
    rw [eq]
    apply sum_le_sum
    intro v m
    obtain ⟨pos,rank⟩ := mem_filter.mp m
    rw [←rank]
    exact Nat.pow_log_le_self 2 (mem_filter.mp pos).2.ne'
  simpa only [upper, part, positive, filter_filter] using And.intro low bound

def bands (D : ℕ) := range (Nat.log 2 D+1)

variable {paths : I → List V}
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {D : ℕ} (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D)

include unique degree

omit [LinearOrder I] in
theorem total (b : I) (h L : ℕ) (length : (paths b).length ≤ L) :
    (∑ j ∈ bands D, 2^j * (listDegreeBucket paths b h j).card) ≤ L*D*(h+1) := by
  have cover (v) (m : v ∈ univ \ (paths b).toFinset) :
      Nat.log 2 (listBranchesThrough paths b h v).card < Nat.log 2 D+1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right ((listBranchesThrough_le_degree unique
      (fun hit => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr hit))).trans (degree v)))
  refine (dyadic _ (fun v => (listBranchesThrough paths b h v).card) _ cover).1.trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
    ((all_weights paths b h).trans ?_)
  calc
    _ ≤ ∑ _ ∈ (paths b).toFinset, D*(h+1) := sum_le_sum fun u _ => Nat.mul_le_mul_right _ (degree u)
    _ = (paths b).toFinset.card * D * (h+1) := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans length))

omit [LinearOrder I] in
theorem per_path (b : I) (h : ℕ) (i : I) :
    (∑ v ∈ (paths i).toFinset \ (paths b).toFinset, (listBranchesThrough paths b h v).card) ≤
      2*∑ j ∈ bands D, 2^j * ((paths i).toFinset ∩ listDegreeBucket paths b h j).card := by
  let d (v) := (listBranchesThrough paths b h v).card
  have cover (v) (m : v ∈ (paths i).toFinset \ (paths b).toFinset) :
      Nat.log 2 (d v) < Nat.log 2 D+1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right ((listBranchesThrough_le_degree unique
      (fun hit => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr hit))).trans (degree v)))
  have eq (j : ℕ) :
      (((paths i).toFinset \ (paths b).toFinset).filter fun v => 0 < d v ∧ Nat.log 2 (d v) = j) =
        (paths i).toFinset ∩ listDegreeBucket paths b h j := by
    ext v
    simp only [listDegreeBucket,weightedDegreeBucket,mem_filter,mem_sdiff,mem_inter,mem_univ,true_and,d]
    tauto
  simpa only [eq,bands] using (dyadic _ d _ cover).2

end OnlineReachabilityPreservers.Late
