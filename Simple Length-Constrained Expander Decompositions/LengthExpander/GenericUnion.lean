import LengthExpander.RoleSelection

/-! Lemma 4.2. The only input from arboricity is the assumed forest bound
on all s-parallel-greedy graphs on exactly |A| vertices. No estimate at
twice this order, or particular growth rate of the bound, is required. -/
namespace LengthExpander.Generic
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {A : NodeWeight V}

/-- A local form of the paper's arboricity hypothesis. A cover may be
padded by empty forests. Overlaps do not affect the upper bound. -/
def ArboricityCap (A : NodeWeight V) (s : ℝ) (K : ℕ) : Prop :=
  ∀ (H : SimpleGraph (DemandCopies A)) (index : Sym2 (DemandCopies A) → ℕ),
    IsRealParallelGreedy H index s → ForestBound H K

theorem cap_order (A : NodeWeight V) : Fintype.card (DemandCopies A) = weightSize A := by
  simp [DemandCopies,Fintype.card_sigma,weightSize]

private theorem one_fiber (u : V) :
    (vertexFiber (fun x : DemandCopies A => x.1) u).card = A u := by
  classical
  let e : {x : DemandCopies A // x.1 = u} ≃ Fin (A u) := {
    toFun := fun x => x.property ▸ x.val.2
    invFun := fun i => ⟨⟨u,i⟩,rfl⟩
    left_inv := by rintro ⟨⟨v,i⟩,h⟩; change v = u at h; subst v; rfl
    right_inv := by intro i; rfl }
  simpa [vertexFiber,Fintype.card_subtype] using Fintype.card_congr e

theorem generic_volume (G : SimpleGraph V) (A : NodeWeight V)
    (w : EdgeLength V) (h s : ℝ) (Cs : List (EdgeLength V))
    (hCs : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s)
    {K : ℕ} (cap : ArboricityCap A s K) :
    sequenceVolume G A h s w Cs ≤ 4 * (K *
      demandVolume G w (realUnionCut Cs s) A (2*h) ((s-1)/2)) := by
  classical
  obtain ⟨Ds,hr,hsize,geo⟩ := real_nonnegativeCut_geometry G A w h s Cs hCs hh (by linarith)
  let a i := demandAllocation (hr i)
  have hfloor := (floor_threshold_bounds hs).1
  have gi := geo.toFloor hh (by linarith : 0 ≤ s)
  have hd := gi.supportDisjoint hh (by omega)
  have hp := gi.parallelGreedy a hh (by omega)
  have hsum : sequenceVolume G A h s w Cs = ∑ i, demandSize (Ds i) := by
    rw [sequenceVolume_eq_sum]
    exact (sum_congr rfl (fun i _ => hsize i)).symm
  rw [hsum]
  refine roles_card a hd ?_ _ ?_
  · intro i u he
    have hu : u.1 = u.2.1 := ((a i).source_vertex u).symm.trans
      ((congrArg Sigma.fst he).trans ((a i).target_vertex u))
    have hf := geo.far i u.1 u.2.1 (Nat.zero_lt_of_lt u.2.2.isLt)
    rw [← hu] at hf
    have hz := hf .nil
    rw [walkLength_nil] at hz
    exact (not_lt_of_ge (mul_nonneg hh (by linarith : 0 ≤ s))) hz
  intro f
  let H := (familyGraph a).comap (role f)
  have hp' := parallelGreedy_comap hp (role f) (role_inj f)
  have hcov := cap H _ ((real_parallelGreedy_iff_floor (by linarith : 0 ≤ s)).mpr hp')
  apply (forest_support hcov).trans
  apply Nat.mul_le_mul_left
  obtain ⟨B,hB,hrel,hcard⟩ := support_demand H
  let π := fun x : DemandCopies A => x.1
  have hpair {u v : V} (huv : 0 < pushDemand π B u v) :
      ∃ x y : DirectedCopies A, copyVertex x = u ∧ copyVertex y = v ∧
        CopyShortPair (familyGraph a) x y := by
    obtain ⟨x,y,hx,hy,hxy⟩ := pushDemand_positive π huv
    refine ⟨role f x,role f y,(role_vertex f x).trans hx,(role_vertex f y).trans hy,?_⟩
    rcases hrel x y hxy with e | ⟨z,hxz,hzy,hne⟩
    · exact Or.inl e
    · exact Or.inr ⟨role f z,hxz,hzy,fun he => hne (role_inj f he)⟩
  rw [← hcard,← pushDemand_size π B]
  apply witness_size_le_volume
  refine ⟨?_,?_,?_⟩
  · have hb := pushDemand_respects π hB
    have he : (fun u => (vertexFiber π u).card * 1) = A := by
      funext u
      rw [mul_one]
      exact one_fiber u
    rw [he] at hb
    exact hb
  · intro u v huv
    obtain ⟨x,y,hx,hy,hxy⟩ := hpair huv
    simpa only [sequenceWeight_zero,hx,hy] using gi.short_pair_near a hh hxy
  · intro u v huv
    obtain ⟨x,y,hx,hy,hxy⟩ := hpair huv
    have hf := geo.short_pair_far a hh hxy
    rw [sequenceWeight_eq_prefix,List.take_length] at hf
    rw [show (2*h)*((s-1)/2) = h*(s-1) by ring]
    unfold realUnionCut
    rw [rescaled_cut_identity w (totalCut Cs) (by linarith : 1 < s)]
    simpa only [hx,hy] using hf

/-- The exact printed loss 8α for any nonnegative real forest bound α.
For an integer arboricity, being at most α means being at most floor α. -/
theorem lemma_4_2 (G : SimpleGraph V) (U : Sym2 V → ℕ) (A : NodeWeight V)
    (w : EdgeLength V) (h s α : ℝ) (Cs : List (EdgeLength V))
    (hCs : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s)
    (hα : 0 ≤ α) (cap : ArboricityCap A s ⌊α⌋₊)
    (hv : 0 < sequenceVolume G A h s w Cs) :
    SparseCut G U w A (2*h) ((s-1)/2)
      (8*α*cutCost G U (totalCut Cs) /
        (sequenceVolume G A h s w Cs:ℝ)) (realUnionCut Cs s) := by
  let M := sequenceVolume G A h s w Cs
  let W := demandVolume G w (realUnionCut Cs s) A (2*h) ((s-1)/2)
  let T := cutCost G U (totalCut Cs)
  have hm : M ≤ 4*(⌊α⌋₊*W) := generic_volume G A w h s Cs hCs hh hs cap
  have hw : 0 < W := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,mul_zero] at hm
    exact (not_le_of_gt hv) hm
  have hM : (0:ℝ) < M := by exact_mod_cast hv
  have hm' : (M:ℝ) ≤ 4*((⌊α⌋₊:ℝ)*W) := by exact_mod_cast hm
  have hb := hm'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.floor_le hα) (Nat.cast_nonneg W)) (by norm_num))
  have hT : 0 ≤ T := cutCost_nonneg G U (nonnegativeCuts_total hCs)
  have hq := (by norm_num : (0:ℝ) ≤ 1).trans (rescaling_ge_one hs)
  refine ⟨fun e => mul_nonneg hq (nonnegativeCuts_total hCs e),hw,?_⟩
  have hcost : cutCost G U (realUnionCut Cs s) ≤ 2*T := by
    unfold realUnionCut
    rw [cutCost_scale]
    exact mul_le_mul_of_nonneg_right (real_rescaling_le_two hs) hT
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hM).mpr
  exact (mul_le_mul hcost hb hM.le (by positivity)).trans_eq (by unfold T W; ring)

end LengthExpander.Generic
