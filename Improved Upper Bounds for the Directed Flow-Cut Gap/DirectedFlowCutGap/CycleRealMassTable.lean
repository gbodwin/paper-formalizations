import DirectedFlowCutGap.CycleIntervalDemand
import DirectedFlowCutGap.WeakCutExactMarginal

/-! Project any exact rounding law to its cardinality classes. -/
namespace DirectedFlowCutGap.CycleRealMassTable

open scoped BigOperators NNReal ENNReal
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle)

private abbrev Edge (n : ℕ) := Fin n × Fin n

structure RealTable (n : ℕ) [NeZero n] (w : Edge n → ℝ≥0) (factor : ℕ) where
  size : Fin (n+1) → ℝ
  entry : Fin (n+1) → Fin n → ℝ
  size_nonnegative : ∀ k, 0 ≤ size k
  normalized : (∑ k, size k) = 1
  lower : ∀ k i, 0 ≤ entry k i
  upper : ∀ k i, entry k i ≤ size k
  totals : ∀ k, (∑ i, entry k i) = (k.val : ℝ)*size k
  intervals : ∀ (k : Fin (n+1)) (s : Fin n) (length : ℕ) (short : length < n),
    1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w →
      size k ≤ ∑ j ∈ Finset.range length, entry k (Fin.ofNat n (s.val+j))
  caps : ∀ i, (∑ k, entry k i) ≤ (factor : ℝ)*(w (arc i) : ℝ)

private theorem cut_as_indices {n : ℕ} [NeZero n] {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (cycle n)) :
    X = (Finset.univ.filter fun i : Fin n => arc i ∈ X).map (indexedArc n) := by
  ext e
  rw [Finset.mem_map]
  constructor
  · intro member
    have present := actual member
    rw [graphEdges_cycle,Finset.mem_map] at present
    obtain ⟨i,_,rfl⟩ := present
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩,rfl⟩
  · rintro ⟨i,member,rfl⟩
    exact (Finset.mem_filter.mp member).2

private theorem cut_card {n : ℕ} [NeZero n] {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (cycle n)) :
    X.card = (Finset.univ.filter fun i : Fin n => arc i ∈ X).card := by
  nth_rewrite 1 [cut_as_indices actual]
  exact Finset.card_map _

private noncomputable def memberIndicator {n : ℕ} (X : Finset (Edge n)) (e : Edge n) : ℝ :=
  if e ∈ X then 1 else 0

private theorem indicator_sum {n : ℕ} [NeZero n] {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (cycle n)) : (∑ i : Fin n, memberIndicator X (arc i)) = X.card := by
  rw [cut_card actual]
  simp [memberIndicator]

private theorem cut_intervals {n : ℕ} [NeZero n] {X : Finset (Edge n)} {w : Edge n → ℝ≥0}
    (valid : IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) w))
    (s : Fin n) {length : ℕ} (short : length < n)
    (active : 1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w) :
    1 ≤ ∑ j ∈ Finset.range length, memberIndicator X (arc (Fin.ofNat n (s.val+j))) := by
  obtain ⟨i,within,present⟩ := CycleIntervalDemand.interval_hit short s w valid active
  have point := Finset.single_le_sum
    (f := fun j => memberIndicator X (arc (Fin.ofNat n (s.val+j))))
    (fun j _ => by unfold memberIndicator; split <;> norm_num)
    (Finset.mem_range.mpr within)
  have one : memberIndicator X (arc (Fin.ofNat n (s.val+i))) = 1 := ite_eq_left present
  rwa [one] at point

private theorem sum_by_cardinality {n : ℕ} (value : Finset (Edge n) → ℝ)
    (supported : ∀ X, value X ≠ 0 → X.card ≤ n) :
    ∑ k : Fin (n+1), ∑ X : Finset (Edge n), (if X.card = k.val then value X else 0) = ∑ X, value X := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  by_cases nonzero : value X ≠ 0
  · let k : Fin (n+1) := ⟨X.card,Nat.lt_succ_of_le (supported X nonzero)⟩
    have equal (j : Fin (n+1)) : X.card = j.val ↔ j = k := by
      constructor
      · intro h
        exact Fin.ext h.symm
      · rintro rfl
        rfl
    simp [equal]
  · simp [not_ne_iff.mp nonzero]

theorem of_rounding {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (rounding : HasEdgeRoundingFactor (cycle n) w (factor : ℝ)) : Nonempty (RealTable n w factor) := by
  classical
  obtain ⟨law,good,marginal⟩ := WeakDecomposition.edge_law_of_exact_factor (cycle n) w _ rounding
  let prob (X : Finset (Edge n)) : ℝ := (law X).toReal
  let within (k : Fin (n+1)) (X : Finset (Edge n)) : ℝ := if X.card = k.val then prob X else 0
  have goodProb (X : Finset (Edge n)) (nonzero : prob X ≠ 0) :
      X ⊆ graphEdges (cycle n) ∧ IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) w) :=
    good X ((law.mem_support_iff X).mpr (fun zero => nonzero (by simp [prob,zero])))
  have cardCap (X : Finset (Edge n)) (nonzero : prob X ≠ 0) : X.card ≤ n :=
    (Finset.card_le_card (goodProb X nonzero).1).trans_eq (UniformCycleEdgeFactor.cycle_card n)
  have wNonneg (k : Fin (n+1)) (X : Finset (Edge n)) : 0 ≤ within k X := by
    unfold within
    split
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  let size (k : Fin (n+1)) := ∑ X, within k X
  let entry (k : Fin (n+1)) (i : Fin n) := ∑ X, within k X * memberIndicator X (arc i)
  have normalized : ∑ X, prob X = 1 := by
    unfold prob
    have total : ∑ X, law X = 1 := by simpa only [tsum_fintype] using law.tsum_coe
    rw [← ENNReal.toReal_sum (fun X _ => law.apply_ne_top X),total,ENNReal.toReal_one]
  refine ⟨⟨size,entry,fun k => Finset.sum_nonneg (fun X _ => wNonneg k X),?_,?_,?_,?_,?_,?_⟩⟩
  · change (∑ k : Fin (n+1), ∑ X, (if X.card = k.val then prob X else 0)) = 1
    rw [sum_by_cardinality prob cardCap,normalized]
  · intro k i
    exact Finset.sum_nonneg (fun X _ => mul_nonneg (wNonneg k X) (by unfold memberIndicator; split <;> norm_num))
  · intro k i
    apply Finset.sum_le_sum
    intro X _
    unfold memberIndicator
    split <;> simp [wNonneg]
  · intro k
    change (∑ i, ∑ X, within k X * memberIndicator X (arc i)) = (k.val : ℝ)*∑ X, within k X
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    rw [← Finset.mul_sum]
    by_cases nonzero : prob X ≠ 0
    · rw [indicator_sum (goodProb X nonzero).1]
      by_cases matched : X.card = k.val <;> simp [within,matched,mul_comm]
    · simp [within,not_ne_iff.mp nonzero]
  · intro k s length short active
    change (∑ X, within k X) ≤
      ∑ j ∈ Finset.range length, ∑ X, within k X * memberIndicator X (arc (Fin.ofNat n (s.val+j)))
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro X _
    rw [← Finset.mul_sum]
    by_cases nonzero : prob X ≠ 0
    · have bound := mul_le_mul_of_nonneg_left (cut_intervals (goodProb X nonzero).2 s short active) (wNonneg k X)
      rwa [mul_one] at bound
    · simp [within,not_ne_iff.mp nonzero]
  · intro i
    change (∑ k, ∑ X, within k X * memberIndicator X (arc i)) ≤ _
    have expand (k : Fin (n+1)) (X : Finset (Edge n)) :
        within k X * memberIndicator X (arc i) =
          if X.card = k.val then prob X * memberIndicator X (arc i) else 0 := by
      unfold within
      split <;> simp_all
    rw [show (∑ k, ∑ X, within k X * memberIndicator X (arc i)) =
        (∑ k : Fin (n+1), ∑ X : Finset (Edge n),
          if X.card = k.val then prob X * memberIndicator X (arc i) else 0) by simp only [expand],
      sum_by_cardinality _ (fun X h => cardCap X (fun zero => h (by simp [zero])))]
    have bound := marginal (arc i)
    rw [PMF.toOuterMeasure_apply_fintype,ENNReal.toReal_sum] at bound
    · have terms (X : Finset (Edge n)) :
          ({Y | arc i ∈ Y}.indicator law X).toReal = prob X * memberIndicator X (arc i) := by
        by_cases h : arc i ∈ X <;> simp [Set.indicator,h,prob,memberIndicator]
      simpa only [terms] using bound
    · intro X _
      by_cases h : arc i ∈ X <;> simp [Set.indicator,h,law.apply_ne_top]

end DirectedFlowCutGap.CycleRealMassTable
