import DirectedFlowCutGap.LabelledSurplusDraw
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! Optional heavy-arc removal exposes separate guarded blocks while keeping
all threshold demands and the factor at the original total weight. -/
namespace DirectedFlowCutGap.LabelledHeavyResidual

open scoped NNReal NNRat ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open HeavyResidualSurplusQuota (heavy remove remove_total_le join_good)
open ExactFlowCutGap (efg)
open WeakDecomposition (familyLaw familyLaw_support familyLaw_marginal)

def build {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin (2*n)) : Finset (Edge n) :=
  let H := heavy A w
  LabelledSurplusDraw.build (remove A H) w label i ∪ H

theorem build_spec {n k : Nat} (nodes : 2 ≤ n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (weight : 1 ≤ totalEdgeWeight (graph A) (weights w))
    (checked : LabelledSurplusDraw.check (remove A (heavy A w)) w label = true) :
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤
      8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  classical
  let H := heavy A w
  let R := remove A H
  let W := totalEdgeWeight (graph A) (weights w)
  let V := totalEdgeWeight (graph R) (weights w)
  have positive : 0<n := by omega
  have slotPositive : 0<2*n := by omega
  have residue := LabelledSurplusDraw.build_spec positive R w label checked
  have actual : H ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have ordered : efg n V ≤ efg n W := ExactFlowCutGap.efg_mono_weight positive (remove_total_le A w H)
  have enough : 1 ≤ efg n W := by
    have mono := ExactFlowCutGap.efg_mono_weight positive weight
    rwa [ExactFlowCutGap.efg_one_budget_eq_one nodes] at mono
  refine ⟨?_, ?_⟩
  · apply familyLaw_support slotPositive (build A w label)
    intro i
    let X := LabelledSurplusDraw.build R w label i
    have inLaw : X ∈ (familyLaw slotPositive (LabelledSurplusDraw.build R w label)).support := by
      unfold familyLaw
      apply (PMF.mem_support_map_iff _ _ _).mpr
      exact ⟨i,(PMF.mem_support_uniformOfFinset_iff _ i).mpr (Finset.mem_univ _),rfl⟩
    have cut := residue.1 X inLaw
    have valid : Good R w X := ⟨cut.1, fun s t demand => cut.2 s t ((demands_iff R w (s,t)).mp demand)⟩
    have lifted := join_good A w H X actual valid
    exact ⟨lifted.1, fun s t demand => lifted.2 s t ((demands_iff A w (s,t)).mpr demand)⟩
  · intro e
    rw [familyLaw_marginal]
    by_cases paid : e ∈ H
    · have chosen : (1/8 : ℚ≥0) ≤ originalWeight A w e := (Finset.mem_filter.mp paid).2
      have lower : (1 / 8 : ℝ) ≤ (originalWeight A w e : ℝ) := by
        have casted := (NNRat.cast_le (K := ℝ)).mpr chosen
        simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using casted
      have adjacent : (graph A).Adj e.1 e.2 := (mem_graphEdges (graph A) e).mp (actual paid)
      have original : (originalWeight A w e : ℝ≥0) = weights w e :=
        (RationalEdgeDecomposition.originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ adjacent)
      have arcLower : (1/8 : ℝ) ≤ (weights w e : ℝ) := by
        have cast_eq : ((originalWeight A w e : ℝ≥0) : ℝ) = (originalWeight A w e : ℝ) :=
          Nonneg.coe_nnratCast _
        exact lower.trans_eq (cast_eq.symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) original))
      have all : (Finset.univ.filter fun i => e ∈ build A w label i) = (Finset.univ : Finset (Fin (2*n))) := by
        ext i
        simp [build,H,paid,Finset.mem_union]
      rw [all,Finset.card_univ,Fintype.card_fin,div_self (Nat.cast_ne_zero.mpr slotPositive.ne')]
      calc
        (1 : ℝ) = 8*1*(1/8) := by norm_num
        _ ≤ 8*(efg n W : ℝ)*(weights w e : ℝ) := by
          have factor : (1 : ℝ) ≤ (efg n W : ℝ) := by exact_mod_cast enough
          gcongr
    · have estimate := residue.2 e
      rw [familyLaw_marginal] at estimate
      have same : (Finset.univ.filter fun i => e ∈ build A w label i) =
          Finset.univ.filter fun i => e ∈ LabelledSurplusDraw.build R w label i := by
        ext i
        simp only [Finset.mem_filter,build,H,R,Finset.mem_union,paid,or_false]
      rw [same]
      apply estimate.trans
      change 8*(efg n V : ℝ)*(weights w e : ℝ) ≤ 8*(efg n W : ℝ)*(weights w e : ℝ)
      gcongr

end DirectedFlowCutGap.LabelledHeavyResidual
