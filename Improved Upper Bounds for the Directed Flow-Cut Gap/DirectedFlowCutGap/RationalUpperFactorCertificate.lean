import DirectedFlowCutGap.CompactExactCutLaw
import DirectedFlowCutGap.RationalExactEdgeOracle

/-! Check a compact rational upper-factor witness for arbitrary digraphs. -/
namespace DirectedFlowCutGap.RationalUpperFactorCertificate

open scoped BigOperators NNReal NNRat
open CompactExactCutLaw (Edge rationalWeight rationalWeight_eq)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)

def check {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ) : Bool :=
  let original := demands A w
  decide (s ≤ n*n+1 ∧
    (∀ i, RationalExactEdgeOracle.checkDemandCut A original (cut i) = true) ∧
    (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
    (∀ e, (∑ i, if e ∈ cut i then mass i else 0) ≤ (factor : ℚ)*rationalWeight w e))

private theorem mass_real {s : ℕ} {E : Type*} [DecidableEq E]
    (cut : Fin s → Finset E) (mass : Fin s → ℚ) (e : E) :
    ((∑ i, if e ∈ cut i then mass i else 0 : ℚ) : ℝ) =
      ∑ i, if e ∈ cut i then (mass i : ℝ) else 0 := by
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem check_sound {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : check A w factor cut mass = true) :
    HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ) := by
  classical
  obtain ⟨_,allCuts,nonnegative,normal,within⟩ := of_decide_eq_true accepted
  let G := graph A
  have valid (i : Fin s) : cut i ⊆ graphEdges G ∧
      IsIntegralEdgeCut G (cut i) (edgeThresholdDemands G (weights w)) := by
    have good := (RationalExactEdgeOracle.checkDemandCut_original_iff A w (cut i)).mp (allCuts i)
    exact ⟨good.1,fun u v demand => good.2 u v ((RationalEdgeThresholds.demands_iff A w (u,v)).mpr demand)⟩
  let lambda (i : Fin s) : ℝ := (mass i : ℝ)
  have positive (i : Fin s) : 0 ≤ lambda i := by
    change (0 : ℝ) ≤ (mass i : ℝ)
    exact_mod_cast nonnegative i
  have normalized : ∑ i, lambda i = 1 := by
    change (∑ i, (mass i : ℝ)) = 1
    exact_mod_cast normal
  have caps (e : Edge n) : (∑ i, if e ∈ cut i then lambda i else 0) ≤
      (factor : ℝ)*(weights w e : ℝ) := by
    have real := Rat.cast_le (K := ℝ).mpr (within e)
    simpa only [mass_real,Rat.cast_mul,Rat.cast_natCast,rationalWeight_eq] using real
  refine ⟨Nat.cast_nonneg _,fun price => ?_⟩
  let charge (i : Fin s) : ℝ := edgeCutCost G price (cut i)
  let budget : ℝ := (factor : ℝ)*(weightedEdgeCost G price (weights w) : ℝ)
  have charge_sum (i : Fin s) : charge i = ∑ e ∈ graphEdges G, if e ∈ cut i then (price e : ℝ) else 0 := by
    rw [show charge i = (edgeCutCost G price (cut i) : ℝ) from rfl,
      edgeCutCost_eq_sum_of_subset G price (valid i).1,NNReal.coe_sum,← Finset.sum_filter]
    have eq : (graphEdges G).filter (· ∈ cut i) = cut i := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(valid i).1 h,h⟩⟩
    rw [eq]
  have average : (∑ i, lambda i*charge i) ≤ budget := by
    simp only [charge_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold budget
    rw [weightedEdgeCost,NNReal.coe_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have same : (∑ i, lambda i*(if e ∈ cut i then (price e : ℝ) else 0)) =
        (∑ i, if e ∈ cut i then lambda i else 0)*(price e : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    rw [same,NNReal.coe_mul]
    calc
      _ ≤ ((factor : ℝ)*(weights w e : ℝ))*(price e : ℝ) :=
        mul_le_mul_of_nonneg_right (caps e) (price e).coe_nonneg
      _ = _ := by ring
  have choose : ∃ i, charge i ≤ budget := by
    by_contra! expensive
    obtain ⟨j,_,hit⟩ : ∃ j ∈ (Finset.univ : Finset (Fin s)), 0 < lambda j := by
      by_contra! no
      have zero : ∑ i, lambda i = 0 := Finset.sum_eq_zero (fun i member =>
        le_antisymm (no i member) (positive i))
      linarith
    have strict : 0 < ∑ i, lambda i*(charge i-budget) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (positive i) (sub_nonneg.mpr (expensive i).le))
        ⟨j,Finset.mem_univ _,mul_pos hit (sub_pos.mpr (expensive j))⟩
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,normalized,one_mul] at strict
    exact (not_lt_of_ge average) (sub_pos.mp strict)
  obtain ⟨i,affordable⟩ := choose
  exact ⟨cut i,(valid i).1,(valid i).2,affordable⟩

theorem exists_sparse_certificate {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (certified : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ s, s ≤ (graphEdges (graph A)).card+1 ∧
      ∃ (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ), check A w factor cut mass = true := by
  obtain ⟨s,_,size,cut,mass,valid,positive,normalized,caps⟩ :=
    CompactExactCutLaw.edge_sparse_upper_witness A w factor certified
  refine ⟨s,size,cut,mass,?_⟩
  have completeCount : (graphEdges (graph A)).card ≤ n*n :=
    (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
  unfold check
  apply decide_eq_true
  refine ⟨size.trans (Nat.add_le_add_right completeCount 1),fun i => ?_,positive,normalized,caps⟩
  apply (RationalExactEdgeOracle.checkDemandCut_original_iff A w (cut i)).mpr
  exact ⟨(valid i).1,fun u v listed => (valid i).2 u v ((RationalEdgeThresholds.demands_iff A w (u,v)).mp listed)⟩

theorem exists_certificate {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (certified : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ (s : ℕ) (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ),
      check A w factor cut mass = true := by
  obtain ⟨s,_,cut,mass,accepted⟩ := exists_sparse_certificate A w factor certified
  exact ⟨s,cut,mass,accepted⟩

end DirectedFlowCutGap.RationalUpperFactorCertificate
