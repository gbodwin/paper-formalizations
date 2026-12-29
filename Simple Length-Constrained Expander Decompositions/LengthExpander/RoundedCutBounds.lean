import LengthExpander.RealUnionSparsity

/-! Preserve the actual real scale hs. Round only the hop count of the
bipartite demand graph to the nearest even integer, breaking ties upwards.
Every walk across the bipartition has odd length. -/
namespace LengthExpander
open SimpleGraph
attribute [local instance] Classical.propDecidable

noncomputable def evenThreshold (s : ℝ) : ℕ := 2 * ((⌊s⌋₊ + 1) / 2)

theorem evenThreshold_bounds {s : ℝ} (hs : 2 ≤ s) :
    2 ≤ evenThreshold s ∧ ⌊s⌋₊ ≤ evenThreshold s ∧
    (evenThreshold s : ℝ) ≤ s+1 ∧ s < (evenThreshold s : ℝ)+1 := by
  obtain ⟨h2,hl,_⟩ := floor_threshold_bounds hs
  have hlo : ⌊s⌋₊ ≤ evenThreshold s := by unfold evenThreshold; omega
  have hhi : evenThreshold s ≤ ⌊s⌋₊ + 1 := by unfold evenThreshold; omega
  have hlo' : (⌊s⌋₊:ℝ) ≤ evenThreshold s := by exact_mod_cast hlo
  have hhi' : (evenThreshold s:ℝ) ≤ (⌊s⌋₊:ℝ)+1 := by exact_mod_cast hhi
  exact ⟨h2.trans hlo,hlo,by linarith,by linarith [Nat.lt_floor_add_one s]⟩

/-- The reader-facing expression, including the endpoint convention. -/
theorem evenThreshold_eq {s : ℝ} (hs : 2 ≤ s) :
    evenThreshold s = 2 * ⌊(s+1)/2⌋₊ := by
  obtain ⟨_,_,hl,hu⟩ := evenThreshold_bounds hs
  let r := (⌊s⌋₊ + 1) / 2
  have he : (evenThreshold s:ℝ) = 2*(r:ℝ) := by unfold evenThreshold; push_cast; rfl
  have hf : ⌊(s+1)/2⌋₊ = r :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith,by linarith⟩
  rw [hf]
  rfl

/-- Thus the rounded exponent implies the floor bound and is at most 3/s. -/
theorem evenThreshold_exponent {s : ℝ} (hs : 2 ≤ s) :
    2 / (evenThreshold s:ℝ) ≤ 2 / (⌊s⌋₊:ℝ) ∧ 2 / (evenThreshold s:ℝ) ≤ 3/s := by
  obtain ⟨ht,hlo,_,hu⟩ := evenThreshold_bounds hs
  have ht' : (2:ℝ) ≤ evenThreshold s := by exact_mod_cast ht
  have hf : (2:ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast (floor_threshold_bounds hs).1
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith) (by exact_mod_cast hlo),
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)⟩

variable {V : Type*} [Fintype V] {A : NodeWeight V} {k : ℕ} {D : Fin k → Demand V}

private theorem switch_side (a : ∀ i, DemandAllocation (D i) A)
    {x y : DirectedCopies A} (h : (familyGraph a).Adj x y) :
    x.isLeft ≠ y.isLeft := by
  rcases h with ⟨i,t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [DemandAllocation.left,DemandAllocation.right]

private theorem walk_parity (a : ∀ i, DemandAllocation (D i) A)
    {x y : DirectedCopies A} (p : (familyGraph a).Walk x y) :
    p.length % 2 = 0 ↔ x.isLeft = y.isLeft := by
  induction p with
  | nil => simp
  | @cons x z y hxz q ih =>
    have hx := switch_side a hxz
    rw [Walk.length_cons]
    cases h₁ : x.isLeft <;> cases h₂ : z.isLeft <;> cases h₃ : y.isLeft <;>
      simp [h₁,h₂,h₃] at hx ih ⊢ <;> omega

/-- No even detour can connect the endpoints of a demand edge. -/
theorem family_evenThreshold (a : ∀ i, DemandAllocation (D i) A) {s : ℝ}
    (hp : IsParallelGreedy (familyGraph a) (reverseIndex a) ⌊s⌋₊) :
    IsParallelGreedy (familyGraph a) (reverseIndex a) (evenThreshold s) := by
  refine ⟨hp.matching,?_⟩
  intro x y hxy p hl he
  have hodd : p.length % 2 ≠ 0 := fun h => switch_side a hxy ((walk_parity a p).mp h)
  refine hp.earlierFar x y hxy p ?_ he
  unfold evenThreshold at hl
  omega

/-- One actual graph for both estimates. No rounding of cut lengths occurs. -/
theorem rounded_volume_bounds (G : SimpleGraph V) (A : NodeWeight V)
    (w : EdgeLength V) (h s : ℝ) (Cs : List (EdgeLength V))
    (hCs : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s) :
    (sequenceVolume G A h s w Cs : ℝ) ≤
      8*(evenThreshold s:ℝ)*(2*(weightSize A:ℝ))^(2/(evenThreshold s:ℝ))*weightSize A ∧
    sequenceVolume G A h s w Cs ≤ 8*(densityBudget (2*weightSize A) (evenThreshold s)+1)*
      demandVolume G w (realUnionCut Cs s) A (2*h) ((s-1)/2) := by
  obtain ⟨Ds,hr,hsize,geo⟩ := real_nonnegativeCut_geometry G A w h s Cs hCs hh (by linarith)
  let a i := demandAllocation (hr i)
  have hfloor := (floor_threshold_bounds hs).1
  have gi := geo.toFloor hh (by linarith : 0 ≤ s)
  have hp := family_evenThreshold a (s := s) (gi.parallelGreedy a hh (by omega))
  have ht := (evenThreshold_bounds hs).1
  have he : Fintype.card (familyGraph a).edgeSet = sequenceVolume G A h s w Cs := by
    rw [familyGraph_edge_card a (gi.supportDisjoint hh (by omega)),sequenceVolume_eq_sum]
    exact Finset.sum_congr rfl (fun i _ => hsize i)
  constructor
  · have hb := parallelGreedy_edge_budget hp ht
    rw [he,card_directedCopies] at hb
    push_cast at hb
    linarith
  obtain ⟨E,hE,hshort,hm⟩ := exists_integral_dispersion hp ht
  have hw : CutWitness G w (realUnionCut Cs s) A (2*h) ((s-1)/2) E := by
    refine ⟨hE,?_,?_⟩
    · intro u v huv
      obtain ⟨x,y,hx,hy,hxy⟩ := hshort u v huv
      simpa only [sequenceWeight_zero,hx,hy] using gi.short_pair_near a hh hxy
    · intro u v huv
      obtain ⟨x,y,hx,hy,hxy⟩ := hshort u v huv
      have hf := geo.short_pair_far a hh hxy
      rw [sequenceWeight_eq_prefix,List.take_length] at hf
      rw [show (2*h)*((s-1)/2) = h*(s-1) by ring]
      unfold realUnionCut
      rw [rescaled_cut_identity w (totalCut Cs) (by linarith : 1 < s)]
      simpa only [hx,hy] using hf
  rw [he] at hm
  exact hm.trans (Nat.mul_le_mul_left _ (witness_size_le_volume hw))

/-- Theorem 5.1 with the parity-sensitive exponent. -/
theorem rounded_decomposition (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (A : NodeWeight V) (w : EdgeLength V) (h s φ : ℝ)
    (hh : 0 ≤ h) (hs : 2 ≤ s) (hφ : 0 ≤ φ) :
    ∃ C, IsDecomposition G U w A h s φ
      (8*(evenThreshold s:ℝ)*(2*(weightSize A:ℝ))^(2/(evenThreshold s:ℝ))) C := by
  obtain ⟨Cs,hCs,hExp,_⟩ := exists_finite_maximal_sequence G U A h s φ hh (by linarith) w
  refine ⟨totalCut Cs,sequence_total_nonneg hCs,?_,hExp⟩
  have hv := (rounded_volume_bounds G A w h s Cs (sparseSequence_nonnegative hCs) hh hs).1
  exact (sparseSequence_cost_le_volume hCs).trans
    ((mul_le_mul_of_nonneg_left hv hφ).trans_eq (by ring))

/-- Theorem 4.1 with the parity-sensitive exponent. -/
theorem rounded_union (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (A : NodeWeight V) (w : EdgeLength V) (h s : ℝ) (Cs : List (EdgeLength V))
    (hCs : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s)
    (hvol : 0 < sequenceVolume G A h s w Cs) :
    SparseCut G U w A (2*h) ((s-1)/2)
      (512*(evenThreshold s:ℝ)*(weightSize A:ℝ)^(2/(evenThreshold s:ℝ))*
       cutCost G U (totalCut Cs) / (sequenceVolume G A h s w Cs:ℝ)) (realUnionCut Cs s) := by
  let t := evenThreshold s
  let K := densityBudget (2*weightSize A) t + 1
  let M := sequenceVolume G A h s w Cs
  let W := demandVolume G w (realUnionCut Cs s) A (2*h) ((s-1)/2)
  let T := cutCost G U (totalCut Cs)
  have hM : (0:ℝ) < M := by exact_mod_cast hvol
  have hm : M ≤ 8*K*W := (rounded_volume_bounds G A w h s Cs hCs hh hs).2
  have hw : 0 < W := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hm
    exact (not_le_of_gt hvol) hm
  have hn : 0 < weightSize A := hw.trans_le (volume_le_weightSize _ _ _ _ _ _)
  have hL := union_loss_bound hn (evenThreshold_bounds hs).1
  have hT : 0 ≤ T := cutCost_nonneg G U (nonnegativeCuts_total hCs)
  have hq := (by norm_num : (0:ℝ) ≤ 1).trans (rescaling_ge_one hs)
  refine ⟨fun e => mul_nonneg hq (nonnegativeCuts_total hCs e),hw,?_⟩
  have hcost : cutCost G U (realUnionCut Cs s) ≤ 2*T := by
    unfold realUnionCut
    rw [cutCost_scale]
    exact mul_le_mul_of_nonneg_right (real_rescaling_le_two hs) hT
  have hcast : (M:ℝ) ≤ 8*(K:ℝ)*W := by exact_mod_cast hm
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hM).mpr
  calc
    _ ≤ 2*T*(8*(K:ℝ)*W) := mul_le_mul hcost hcast hM.le (by positivity)
    _ = (16*(K:ℝ))*T*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hT) (Nat.cast_nonneg W)

end LengthExpander
