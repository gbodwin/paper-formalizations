import DirectedFlowCutGap.CircularCycleCuts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Cardinality classes combine into a finite cyclic cut law. -/
namespace DirectedFlowCutGap.CyclePrefixCertificate

open scoped BigOperators NNReal
open CircularCoverRounding CircularCycleCuts
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle)

private abbrev Edge (n : ℕ) := Fin n × Fin n

/-- The common denominator is the sum of the class sizes. The prefix
constraints are homogeneous within each cardinality class. -/
structure Certificate (n : ℕ) [NeZero n] (w : Edge n → ℝ≥0) (factor : ℕ) where
  size : Fin (n+1) → ℕ
  classPrefix : ∀ k, Prefix n (size k) k.val
  positive : 0 < ∑ k, size k
  covers : ∀ (k : Fin (n+1)) (s : Fin n) (length : ℕ) (short : length < n),
    1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w →
      (classPrefix k).mass s.val + (size k : ℤ) ≤ (classPrefix k).mass (s.val+length)
  caps : ∀ i : Fin n,
    ((∑ k, ((classPrefix k).mass (i.val+1) - (classPrefix k).mass i.val) : ℤ) : ℝ) ≤
      ((∑ k, size k : ℕ) : ℝ)*(factor : ℝ)*(w (arc i) : ℝ)

private theorem index_count {n : ℕ} (size : Fin (n+1) → ℕ) :
    Fintype.card (Σ k, Fin (size k)) = ∑ k, size k := by
  simp [Fintype.card_sigma]

private theorem cut_count {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (C : Certificate n w factor) (i : Fin n) :
    (∑ z : Σ k, Fin (C.size k), if arc i ∈ cut (C.classPrefix z.1) z.2.val then (1 : ℤ) else 0) =
      ∑ k, ((C.classPrefix k).mass (i.val+1) - (C.classPrefix k).mass i.val) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_eq_sum_range (fun r => if arc i ∈ cut (C.classPrefix k) r then (1 : ℤ) else 0)]
  by_cases positive : 0 < C.size k
  · exact marginal_numerator (C.classPrefix k) positive i
  · have empty : C.size k = 0 := Nat.eq_zero_of_not_pos positive
    have lo := (C.classPrefix k).increment_nonneg i.val
    have hi := (C.classPrefix k).increment_le i.val
    have emptyRange : Finset.range (C.size k) = ∅ := by simp [empty]
    rw [emptyRange,Finset.sum_empty]
    omega

theorem exists_valid_family {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (C : Certificate n w factor) :
    ∃ X : (Σ k, Fin (C.size k)) → Finset (Edge n),
      (∀ z, X z ⊆ graphEdges (cycle n) ∧ IsIntegralEdgeCut (cycle n) (X z) (edgeThresholdDemands (cycle n) w)) ∧
      ∀ i : Fin n,
        ((∑ z, if arc i ∈ X z then 1 else 0 : ℤ) : ℝ) ≤
          ((∑ k, C.size k : ℕ) : ℝ)*(factor : ℝ)*(w (arc i) : ℝ) := by
  refine ⟨fun z => cut (C.classPrefix z.1) z.2.val,fun z => ⟨cut_actual _ _,cut_valid _ (Nat.zero_lt_of_lt z.2.isLt) _ _ (C.covers z.1)⟩,?_⟩
  intro i
  rw [cut_count]
  exact C.caps i

theorem edge_rounding {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (C : Certificate n w factor) : HasEdgeRoundingFactor (cycle n) w (factor : ℝ) := by
  classical
  obtain ⟨X,valid,marginal⟩ := exists_valid_family C
  let I := Σ k, Fin (C.size k)
  let count : ℕ := ∑ k, C.size k
  have card : Fintype.card I = count := index_count C.size
  have positive : 0 < count := C.positive
  let : Nonempty I := Fintype.card_pos_iff.mp (card ▸ positive)
  refine ⟨Nat.cast_nonneg _, fun price => ?_⟩
  let cost (z : I) : ℝ := edgeCutCost (cycle n) price (X z)
  let budget : ℝ := (factor : ℝ)*(weightedEdgeCost (cycle n) price w : ℝ)
  have sums (z : I) : cost z = ∑ i : Fin n, if arc i ∈ X z then (price (arc i) : ℝ) else 0 := by
    rw [show cost z = (edgeCutCost (cycle n) price (X z) : ℝ) from rfl,
      edgeCutCost_eq_sum_of_subset _ _ (valid z).1, NNReal.coe_sum]
    have picked : X z = (Finset.univ.filter fun i : Fin n => arc i ∈ X z).map (indexedArc n) := by
      ext e
      rw [Finset.mem_map]
      constructor
      · intro member
        have actual := (valid z).1 member
        rw [graphEdges_cycle,Finset.mem_map] at actual
        obtain ⟨i,_,rfl⟩ := actual
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩,rfl⟩
      · rintro ⟨i,member,rfl⟩
        exact (Finset.mem_filter.mp member).2
    conv_lhs => rw [picked,Finset.sum_map,Finset.sum_filter]
    rfl
  have weight_sum : (weightedEdgeCost (cycle n) price w : ℝ) =
      ∑ i : Fin n, (price (arc i) : ℝ)*(w (arc i) : ℝ) := by
    simp only [weightedEdgeCost,graphEdges_cycle,Finset.sum_map,NNReal.coe_sum,NNReal.coe_mul]
    rfl
  have average : (∑ z : I, cost z) ≤ (count : ℝ)*budget := by
    simp only [sums]
    rw [Finset.sum_comm]
    unfold budget
    rw [weight_sum,← mul_assoc,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have count_weight : (∑ z : I, if arc i ∈ X z then (price (arc i) : ℝ) else 0) =
        ((∑ z : I, if arc i ∈ X z then 1 else 0 : ℤ) : ℝ)*(price (arc i) : ℝ) := by
      rw [Int.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      split <;> simp_all
    rw [count_weight]
    calc
      _ ≤ (((count : ℝ)*(factor : ℝ))*(w (arc i) : ℝ))*(price (arc i) : ℝ) :=
        mul_le_mul_of_nonneg_right (marginal i) (price (arc i)).coe_nonneg
      _ = _ := by ring
  have witness : ∃ z : I, cost z ≤ budget := by
    by_contra! fails
    have strict := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset I))
      (f := fun _ => budget) Finset.univ_nonempty (fun z _ => fails z)
    rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at strict
    exact (not_lt_of_ge average) strict
  obtain ⟨z,affordable⟩ := witness
  exact ⟨X z,(valid z).1,(valid z).2,affordable⟩

end DirectedFlowCutGap.CyclePrefixCertificate
