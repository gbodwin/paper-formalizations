import DirectedFlowCutGap.NormalizedSurplusQuota

/-! Estimate the weight of the nonmandatory portion of a path using a
common ceiling and the total excess above that ceiling. -/
namespace DirectedFlowCutGap.SurplusExcess

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory mandatory_on_path)
open RationalMandatoryQuotaFamily (mass)
open ExactFlowCutGap (efg)

def excess {n : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0) : ℚ≥0 :=
  ∑ e ∈ Finset.univ \ mandatory A w, (originalWeight A w e - ceiling)

def admitted {n : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0) : Prop :=
  4 ≤ n ∧ 1 < originalTotal A w ∧
    ((n - 1 - (mandatory A w).card : Nat) : ℚ≥0) * ceiling + excess A w ceiling ≤ 3/4

instance {n : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0) :
    Decidable (admitted A w ceiling) := by unfold admitted; infer_instance

def admittedWithin {n : Nat} (A : Adjacency n) (w : Weights n) (maxEdges : Nat) (ceiling : ℚ≥0) : Prop :=
  4 ≤ n ∧ 1 < originalTotal A w ∧
    ((maxEdges - (mandatory A w).card : Nat) : ℚ≥0) * ceiling + excess A w ceiling ≤ 3/4

instance {n : Nat} (A : Adjacency n) (w : Weights n) (maxEdges : Nat) (ceiling : ℚ≥0) :
    Decidable (admittedWithin A w maxEdges ceiling) := by unfold admittedWithin; infer_instance

private theorem off_budget {n maxEdges : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0)
    (yes : admittedWithin A w maxEdges ceiling) {s t : Fin n} (p : SimplePath (graph A) s t)
    (length : p.edgeLength ≤ maxEdges) (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    (∑ e ∈ p.edges \ mandatory A w, originalWeight A w e) ≤ 3/4 := by
  let M := mandatory A w
  have within : M ⊆ p.edges := mandatory_on_path A w yes.2.1.le p far
  have cap : p.edges.card ≤ maxEdges := p.card_edges ▸ length
  have amount : (p.edges \ M).card ≤ maxEdges - M.card := by
    rw [Finset.card_sdiff_of_subset within]
    exact Nat.sub_le_sub_right cap _
  have pool : p.edges \ M ⊆ Finset.univ \ M :=
    fun e found => Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp found).2⟩
  calc
    _ ≤ ∑ e ∈ p.edges \ M, (ceiling + (originalWeight A w e - ceiling)) := by
      apply Finset.sum_le_sum
      intro e _
      exact le_add_tsub
    _ = ((p.edges \ M).card : ℚ≥0) * ceiling +
        ∑ e ∈ p.edges \ M, (originalWeight A w e - ceiling) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ ((maxEdges - M.card : Nat) : ℚ≥0) * ceiling + excess A w ceiling :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr amount) zero_le)
        (Finset.sum_le_sum_of_subset pool)
    _ ≤ 3/4 := yes.2.2

private theorem mandatory_mass {n maxEdges : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0)
    (yes : admittedWithin A w maxEdges ceiling) {s t : Fin n} (p : SimplePath (graph A) s t)
    (length : p.edgeLength ≤ maxEdges) (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    (1/4 : ℚ≥0) ≤ mass A w (mandatory A w) := by
  have within := mandatory_on_path A w yes.2.1.le p far
  have weightsExact : ((∑ e ∈ p.edges, originalWeight A w e : ℚ≥0) : ℝ≥0) =
      p.edgeWeight (weights w) := by
    rw [NNRat.cast_sum, SimplePath.edgeWeight]
    exact Finset.sum_congr rfl fun e seen => (originalWeight_eq A w e).trans
      (actualEdgeWeight_of_adj _ _ (p.edge_adj seen))
  have distance := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far p
  rw [← weightsExact] at distance
  have enough : 1 ≤ ∑ e ∈ p.edges, originalWeight A w e := by exact_mod_cast distance
  rw [← Finset.sum_sdiff within (f := originalWeight A w)] at enough
  have total : (3/4 : ℚ≥0) + 1/4 = 1 := by norm_num
  exact (add_le_add_iff_left (3/4 : ℚ≥0)).mp
    (total.le.trans (enough.trans (add_le_add (off_budget A w ceiling yes p length far) le_rfl)))

theorem cuts_spec_within {n maxEdges : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0)
    (yes : admittedWithin A w maxEdges ceiling)
    (span : ∀ {s t : Fin n} (p : SimplePath (graph A) s t),
      (s,t) ∈ edgeThresholdDemands (graph A) (weights w) → p.edgeLength ≤ maxEdges) :
    let L := NormalizedSurplusQuota.cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  NormalizedSurplusQuota.cuts_spec_of_mass A w yes.1 yes.2.1 (fun p far => mandatory_mass A w ceiling yes p (span p far) far)

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (ceiling : ℚ≥0)
    (yes : admitted A w ceiling) :
    let L := NormalizedSurplusQuota.cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  apply cuts_spec_within A w ceiling (maxEdges := n-1) yes
  intro s t p _
  have length := p.edgeLength_lt_card
  simp only [Fintype.card_fin] at length
  omega

theorem admits_old_band {n : Nat} (A : Adjacency n) (w : Weights n)
    (band : NormalizedSurplusQuota.Band n (originalTotal A w) (mandatory A w).card) :
    admitted A w (originalTotal A w - 1) := by
  refine ⟨band.1, band.2.1, ?_⟩
  have zero : excess A w (originalTotal A w - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro e found
    have omitted := (Finset.mem_sdiff.mp found).2
    have weight : 1 + originalWeight A w e ≤ originalTotal A w :=
      le_of_not_gt fun heavy => omitted (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heavy⟩)
    exact tsub_eq_zero_of_le ((le_tsub_iff_right band.2.1.le).mpr (by simpa only [add_comm] using weight))
  simpa only [zero, add_zero] using band.2.2

end DirectedFlowCutGap.SurplusExcess
