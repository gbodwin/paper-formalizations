import DirectedFlowCutGap.WeakDecompositionDemandPathSupport

namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

private def start (m : Nat) : Fin (m+2) := ⟨0, by omega⟩
private def finish (m : Nat) : Fin (m+2) := ⟨1, by omega⟩

/-- A separate unit arc followed by a disjoint complete directed graph
on the remaining vertices. -/
def demandSupportExample (m : Nat) : Digraph (Fin (m+2)) where
  Adj u v := (u,v) = (start m,finish m) ∨ (2 ≤ u.val ∧ 2 ≤ v.val ∧ u ≠ v)

noncomputable def demandSupportExampleWeight (m : Nat) (e : Fin (m+2) × Fin (m+2)) : ℝ≥0 :=
  if e = (start m,finish m) then 1 else 1/2

private theorem example_path_side {m : Nat} {s t : Fin (m+2)}
    (p : SimplePath (demandSupportExample m) s t) :
    ∀ i, 2 ≤ (p.vertex i).val ↔ 2 ≤ s.val := by
  apply Fin.induction
  · rw [p.source_eq]
  · intro i ih
    have same : 2 ≤ (p.vertex i.castSucc).val ↔ 2 ≤ (p.vertex i.succ).val := by
      rcases p.adjacent i with bridge | ⟨sourceEdge,targetEdge,_⟩
      · have left : p.vertex i.castSucc = start m := congrArg Prod.fst bridge
        have right : p.vertex i.succ = finish m := congrArg Prod.snd bridge
        simp [left, right, start, finish]
      · exact iff_of_true sourceEdge targetEdge
    exact same.symm.trans ih

private theorem example_bridge_far (m : Nat) :
    (start m,finish m) ∈ edgeThresholdDemands (demandSupportExample m) (demandSupportExampleWeight m) := by
  apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
  intro p
  have nz : 0 < p.edgeLength := by
    apply Nat.pos_of_ne_zero
    intro zero
    have ends : (0 : Fin (p.edgeLength+1)) = Fin.last p.edgeLength := Fin.ext zero.symm
    have same := p.source_eq.symm.trans ((congrArg p.vertex ends).trans p.target_eq)
    have valeq := congrArg Fin.val same
    simp [start, finish] at valeq
  let i : Fin p.edgeLength := ⟨0,nz⟩
  have eq : p.edgeAt i = (start m,finish m) := by
    rcases p.adjacent i with bridge | ⟨dense,_,_⟩
    · exact bridge
    · have src : p.vertex i.castSucc = start m := p.source_eq
      rw [src] at dense
      simp [start] at dense
  rw [SimplePath.edgeWeight]
  calc
    1 = demandSupportExampleWeight m (p.edgeAt i) := by simp [demandSupportExampleWeight,eq]
    _ ≤ ∑ e ∈ p.edges, demandSupportExampleWeight m e :=
      Finset.single_le_sum (fun e _ => bot_le (a := demandSupportExampleWeight m e)) (p.edgeAt_mem_edges i)

/-- The dense component contributes no arc to the original threshold
demand paths, even though every arc in it has positive weight. -/
theorem demandSupportExample_arcs (m : Nat) :
    demandPathArcs (demandSupportExample m) (demandSupportExampleWeight m) = {(start m,finish m)} := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨_,s,t,far,p,inside⟩ := Finset.mem_filter.mp h
    obtain ⟨i, rfl⟩ := (p.mem_edges e).mp inside
    apply Finset.mem_singleton.mpr
    rcases p.adjacent i with bridge | ⟨sourceEdge,_,_⟩
    · exact bridge
    · exfalso
      have sourceDense : 2 ≤ s.val := (example_path_side p i.castSucc).mp sourceEdge
      have targetDense : 2 ≤ t.val := by
        rw [← p.target_eq]
        exact (example_path_side p _).mpr sourceDense
      have distinct : s ≠ t := by
        intro eq
        subst t
        simp [edgeThresholdDemands] at far
      have arc : (demandSupportExample m).Adj s t := Or.inr ⟨sourceDense,targetDense,distinct⟩
      have notBridge : (s,t) ≠ (start m,finish m) := by
        intro eq
        have wrong : s.val = 0 := congrArg (fun e => (e.1 : Fin (m+2)).val) eq
        omega
      have short := edgeDistance_le_of_adj (demandSupportExampleWeight m) arc
      have impossible : (1 : ℝ≥0∞) ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) := by
        have lower : 1 ≤ edgeDistance (demandSupportExample m) (demandSupportExampleWeight m) s t := far
        exact lower.trans (by simpa [demandSupportExampleWeight,notBridge] using short)
      rw [← ENNReal.coe_one,ENNReal.coe_le_coe] at impossible
      have impossibleReal : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast impossible
      norm_num at impossibleReal
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    have arc : (demandSupportExample m).Adj (start m) (finish m) := Or.inl rfl
    have distinct : start m ≠ finish m := by
      intro eq
      have val := congrArg Fin.val eq
      simp [start, finish] at val
    let p := SimplePath.edge arc distinct
    have inside : (start m,finish m) ∈ p.edges := by simp [p]
    exact demandPathArcs_covers _ _ (example_bridge_far m) p inside

end DirectedFlowCutGap.ExactFlowCutGap
