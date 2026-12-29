import LengthExpander.AppendixProposal
import LengthExpander.SourceDetails

/-! Reverse ordering for either matching representation, existence of the
child pairings, and the approved Appendix route to the volume bound in 4.2. -/
namespace LengthExpander.AppendixProposal
open SimpleGraph Finset Generic
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [Fintype V] [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {w : ℕ → EdgeLength V} {h s : ℝ}
    {D : Fin k → Demand V} {π : W → V} {E : Fin k → SimpleGraph W}

/-- The union has the same vertex type as each given matching. This applies
to the literal A.1 graph via literal_trace, and to both roles via directed_trace. -/
theorem union_A2 (m : StageMatch E π D) (geo : RealSequentialDemandGeometry G w h s D)
    (hh : 0 ≤ h) : ∃ idx, IsRealParallelGreedy (layer E 0) idx s := by
  classical
  let stage := fun e : Sym2 W =>
    if he : ∃ i, e ∈ (E i).edgeFinset then (Classical.choose he).val else 0
  have selected (x y : W) (he : (layer E 0).Adj x y) :
      ∃ i : Fin k, (E i).Adj x y ∧ stage s(x,y) = i.val := by
    have h' := (freq_pos E s(x,y)).mp he
    exact ⟨h'.choose,mem_edgeFinset.mp h'.choose_spec,by unfold stage; rw [dite_eq_left h']⟩
  let idx := fun e => k - (stage e + 1)
  refine ⟨idx,?_,?_⟩
  · intro x y z hx hy hEq
    obtain ⟨i,hi,ei⟩ := selected x z hx
    obtain ⟨j,hj,ej⟩ := selected y z hy
    unfold idx at hEq
    rw [ei,ej] at hEq
    have : i = j := Fin.ext (by omega)
    subst j
    exact m.matching _ _ _ _ hi hj
  · intro u v huv p hlen hearly
    obtain ⟨i,hi,ei⟩ := selected u v huv
    obtain ⟨q,hq⟩ := near_of_copy_walk π (w (i.val+1)) h p (G:=G) (by
      intro x y hxy he
      obtain ⟨j,hj,ej⟩ := selected x y hxy
      have hl := hearly _ he
      unfold idx at hl
      rw [ei,ej] at hl
      exact near_length_mono (geo.monotone _ j.val (by omega)) (edge_geometry m geo j hj).1)
    have hf := (edge_geometry m geo i hi).2 q
    nlinarith [mul_le_mul_of_nonneg_right hlen hh]

omit [Fintype V] in
theorem existence_A3 (C : V → Finset V) (hp : ∀ v, v ∉ C v) :
    SourceDetails.TreeMatchings C (fun v => pairChildren v (C v).toList) := by
  classical
  intro v
  have hlen := pairEndpoints_length (pairChildren v (C v).toList)
  apply List.perm_ext_iff_of_nodup
    (pairChildren_nodup v (C v).nodup_toList (by simpa using hp v)) (nodup_toList _)
    |>.mpr
  intro u
  rcases pairChildren_endpoints v (C v).toList with e | e
  · rw [e,length_toList] at hlen
    have he : (C v).card % 2 ≠ 1 := by omega
    simp [SourceDetails.augmentedChildren,he,e]
  · rw [e,List.length_append,length_toList,List.length_singleton] at hlen
    have he : (C v).card % 2 = 1 := by omega
    simp [SourceDetails.augmentedChildren,he,e,or_comm]

theorem layered_volume (G : SimpleGraph V) (A : NodeWeight V)
    (w : EdgeLength V) (h s : ℝ) (Cs : List (EdgeLength V))
    (hCs : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s)
    {K : ℕ} (cap : ArboricityCap A s K) :
    sequenceVolume G A h s w Cs ≤
      4*(K*demandVolume G w (realUnionCut Cs s) A (2*h) ((s-1)/2)) := by
  obtain ⟨D,a,_,_,_,hw,_,hb⟩ := all_cuts G A w h s Cs hCs hh hs
  apply (hb _ cap).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (witness_size_le_volume hw))

end LengthExpander.AppendixProposal
