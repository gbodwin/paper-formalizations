import DirectedFlowCutGap.PeriodicCycleEdgeFactor

/-! The potentially demanded paths of a directed cycle are exactly the
cyclic intervals shorter than one full period. -/
namespace DirectedFlowCutGap.CycleIntervalDemand

open scoped BigOperators NNReal ENNReal
open UniformCycleEdgeFactor (cycle arc vertex_eq)

private abbrev Edge (n : ℕ) := Fin n × Fin n

theorem edgeAt_eq {n : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t)
    (i : Fin p.edgeLength) : p.edgeAt i = arc (Fin.ofNat n (s.val+i.val)) := by
  have first := vertex_eq p i.val i.isLt.le
  have step := p.adjacent i
  change p.vertex i.succ = p.vertex i.castSucc+1 at step
  change (p.vertex i.castSucc,p.vertex i.succ) = _
  rw [step]
  apply congrArg arc
  change p.vertex i.castSucc = s+Fin.ofNat n i.val at first
  rw [first]
  apply Fin.ext
  simp [Fin.val_add,Nat.add_mod_mod]

theorem path_length_eq {n l : ℕ} [NeZero n] {s : Fin n}
    (short : l < n) (p : SimplePath (cycle n) s (s+Fin.ofNat n l)) : p.edgeLength = l := by
  have endpoint := vertex_eq p p.edgeLength le_rfl
  change p.vertex (Fin.last p.edgeLength) = _ at endpoint
  rw [p.target_eq] at endpoint
  have residue := congrArg Fin.val (add_left_cancel endpoint)
  have len : p.edgeLength < n := p.edgeLength_lt_card.trans_eq (Fintype.card_fin n)
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt len,Nat.mod_eq_of_lt short] using residue.symm

theorem path_weight_eq {n : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t)
    (w : Edge n → ℝ≥0) :
    p.edgeWeight w = ∑ j ∈ Finset.range p.edgeLength, w (arc (Fin.ofNat n (s.val+j))) := by
  rw [p.edgeWeight_eq_sum]
  simp only [edgeAt_eq,Fin.sum_univ_eq_sum_range (fun j => w (arc (Fin.ofNat n (s.val+j))))]

theorem demand_iff {n l : ℕ} [NeZero n] (short : l < n) (s : Fin n) (w : Edge n → ℝ≥0) :
    (s,s+Fin.ofNat n l) ∈ edgeThresholdDemands (cycle n) w ↔
      1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w := by
  constructor
  · intro demand
    exact (coe_le_edgeDistance_iff _ _ _ _ 1).mp demand _
  · intro required
    apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
    intro p
    unfold PeriodicCycleEdgeFactor.demandPath at required
    rw [path_weight_eq,path_length_eq short p]
    simpa only [path_weight_eq] using required

theorem interval_hit {n l : ℕ} [NeZero n] (short : l < n) (s : Fin n) (w : Edge n → ℝ≥0)
    {X : Finset (Edge n)} (valid : IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) w))
    (required : 1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w) :
    ∃ j < l, arc (Fin.ofNat n (s.val+j)) ∈ X := by
  let p := PeriodicCycleEdgeFactor.demandPath short s
  obtain ⟨e,inPath,chosen⟩ := valid s _ ((demand_iff short s w).mpr required) p
  obtain ⟨i,hi⟩ := (p.mem_edges e).mp inPath
  refine ⟨i.val,i.isLt,?_⟩
  rw [edgeAt_eq] at hi
  exact hi.symm ▸ chosen

end DirectedFlowCutGap.CycleIntervalDemand
