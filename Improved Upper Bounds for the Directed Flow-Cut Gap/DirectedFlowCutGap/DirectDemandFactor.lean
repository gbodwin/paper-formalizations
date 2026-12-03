import DirectedFlowCutGap.DirectDemandCut

/-! On the recognized threshold-demand class, the forced cut by itself
satisfies the original exact-factor marginal bound. -/
namespace DirectedFlowCutGap.DirectDemandFactor

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalEdgeDecomposition (Good)
open ExactFlowCutGap (efg efg_bound)

def single {n : Nat} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  DirectDemandCut.select A (demands A w)

theorem single_spec {n : Nat} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (chosen : single A w = some X) :
    Good A w X ∧
      ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
        (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (actualEdgeWeight (graph A) (weights w) e : ℝ) := by
  obtain ⟨same,valid⟩ := (DirectDemandCut.select_some_iff A (demands A w) X).mp chosen
  have actual : X ⊆ graphEdges (graph A) := same.symm ▸ DirectDemandCut.forced_subset_actual A _
  refine ⟨⟨actual,valid⟩,fun e => ?_⟩
  by_cases member : e ∈ X
  · let fee (f : Edge n) : ℝ := if f = e then 1 else 0
    have nonneg (f : Edge n) : 0 ≤ fee f := by
      unfold fee
      split <;> norm_num
    obtain ⟨Y,⟨_,cut⟩,bound⟩ := (efg_bound n _ (graph A) (weights w) rfl).real_cost_round fee nonneg
    have feasible : IsIntegralEdgeCut (graph A) Y {d | d ∈ demands A w} :=
      fun s t demand => cut s t ((demands_iff A w _).mp demand)
    have must : e ∈ Y := DirectDemandCut.forced_subset_cut feasible (same ▸ member)
    have paid : (∑ f ∈ Y, fee f) = 1 := by simp [fee,Finset.sum_ite_eq',must]
    have potential : mwPotential (fun f => (actualEdgeWeight (graph A) (weights w) f : ℝ)) fee =
        (actualEdgeWeight (graph A) (weights w) e : ℝ) := by
      simp [mwPotential,fee,ite_mul,Finset.sum_ite_eq']
    rw [paid,potential] at bound
    simpa only [member,ite_true] using bound
  · simp only [member,ite_false]
    exact mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)

def family {n : Nat} (A : Adjacency n) (w : Weights n) :
    Option (List (Finset (Edge n))) :=
  (single A w).map List.singleton

theorem family_spec {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (chosen : family A w = some L) :
    L.length = 1 ∧ (∀ X ∈ L, Good A w X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) *
          (actualEdgeWeight (graph A) (weights w) e : ℝ) := by
  obtain ⟨X,selected,rfl⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨valid,bound⟩ := single_spec A w selected
  refine ⟨rfl,?_,fun e => ?_⟩
  · intro Y found
    exact (List.mem_singleton.mp found).symm ▸ valid
  · simp only [List.singleton, List.length_singleton, Nat.cast_one, div_one]
    by_cases inside : e ∈ X <;> simpa [List.countP_cons, inside] using bound e

end DirectedFlowCutGap.DirectDemandFactor
