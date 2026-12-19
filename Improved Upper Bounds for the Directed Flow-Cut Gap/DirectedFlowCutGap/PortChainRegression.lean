import DirectedFlowCutGap.UnitCostReduction
import DirectedFlowCutGap.LevelCut

/-! Regression for Theorem 29. Vertex 0 has a predecessor and a successor
but serves as a demand source. Removing its core must not erase the demand. -/
namespace DirectedFlowCutGap.PortChainRegression
open UnitCostReduction
open scoped NNReal
noncomputable section

def G : Digraph (Fin 3) :=
  ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 0 ∨ v = 2))⟩

def w (v : Fin 3) : ℝ≥0 := if v = 1 then 1 else 0

def chain : SimplePath G 0 2 where
  edgeLength := 2
  vertex i := i
  source_eq := rfl
  target_eq := rfl
  injective := Function.injective_id
  adjacent i := by fin_cases i <;> simp [G]

theorem source_removed : G.Adj 1 0 ∧ G.Adj 0 1 ∧ (0 : Fin 3) ∈ removed w := by
  exact ⟨Or.inr ⟨rfl,Or.inl rfl⟩,Or.inl ⟨rfl,rfl⟩,by simp [w]⟩

theorem demand : (0,2) ∈ thresholdDemands G w := by
  apply (coe_le_vertexDistance_iff G w 0 2 1).mpr
  intro p
  obtain ⟨i,h,_⟩ := p.exists_adjacent_break (fun v => v = 0) rfl (by decide)
  have edge := p.adjacent i
  change (_ = 0 ∧ _ = 1) ∨ (_ = 1 ∧ _) at edge
  have next : p.vertex i.succ = 1 := edge.elim And.right fun bad =>
    False.elim ((show (0:Fin 3) ≠ 1 by decide) (h.symm.trans bad.1))
  have internal : 1 ∈ p.internalVertices :=
    (p.mem_internalVertices 1).mpr ⟨⟨i.succ,next⟩,by decide,by decide⟩
  have le : w 1 ≤ p.weight w := Finset.single_le_sum (fun _ _ => zero_le) internal
  simpa only [w,ite_true] using le

theorem must_cut_middle (Y : Finset (PreparedVertex w))
    (valid : IsIntegralCut (preparedGraph G w) Y
      (thresholdDemands (preparedGraph G w) (preparedWeight w))) :
    (1 : Fin 3) ∈ pullback w Y := by
  have frac := prepared_fractional (isFractionalCut_thresholdDemands G w)
  have back : IsIntegralCut G (pullback w Y) (thresholdDemands G w) :=
    prepared_integral_pullback Y fun s t st => valid s t (frac s t st)
  obtain ⟨v,hv,mem⟩ := back 0 2 demand chain
  obtain ⟨_,a,b⟩ := (chain.mem_internalVertices v).mp hv
  fin_cases v
  · exact (a rfl).elim
  · exact mem
  · exact (b rfl).elim

end
end DirectedFlowCutGap.PortChainRegression
