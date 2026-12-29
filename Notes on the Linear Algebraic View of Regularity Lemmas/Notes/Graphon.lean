import Notes.Orthogonal

noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Finset
open scoped Classical unitInterval

def IsPartition (P : Finset Cell) :=
  (∀ U ∈ P, U.val.Nonempty) ∧ ∀ x : I, ∃! U, U ∈ P ∧ x ∈ U.val

theorem regions_disjoint {P : Finset Cell} (hp : IsPartition P) :
    (↑(P ×ˢ P) : Set Block).PairwiseDisjoint region := by
  intro p h q h' hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact hne (Prod.ext
    ((hp.2 z.1).unique ⟨(mem_product.mp h).1,hz.1⟩ ⟨(mem_product.mp h').1,hz'.1⟩)
    ((hp.2 z.2).unique ⟨(mem_product.mp h).2,hz.2⟩ ⟨(mem_product.mp h').2,hz'.2⟩))

theorem extract {B : H} {k : ℕ} (h : Cost atoms k B) :
    ∃ P : Finset Cell, IsPartition P ∧ P.card ≤ 4^k ∧ ∀ p ∈ P ×ˢ P, ConstantOn B p := by
  obtain ⟨ι,_,l,hl,hc,hb⟩ := refinement h
  let P := (univ.image l).filter fun U => U.val.Nonempty
  refine ⟨P,⟨fun U hU => (mem_filter.mp hU).2,?_⟩,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hi'⟩ := hl x
    refine ⟨l i,⟨mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),x,hi⟩,hi⟩,?_⟩
    rintro U ⟨hu,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact congrArg l (hi' j hx)
  · exact (card_filter_le _ _).trans (card_image_le.trans (by simpa using hc))
  · rintro ⟨U,W⟩ hp
    obtain ⟨hu,hw⟩ := mem_product.mp hp
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp hw).1
    change l i = U at hi
    change l j = W at hj
    subst U W
    exact hb i j

def errors (W : I × I → ℝ) (p : Block) (c : ℝ) : Set ℝ :=
  {x | ∃ q, Sub q p ∧ x =
    |(∫ z in region q, W z) - c * (volume.real q.1.val * volume.real q.2.val)|}

def discrepancy (W : I × I → ℝ) (p : Block) :=
  sInf (Set.range fun c => sSup (errors W p c))

theorem compare (W : I × I → ℝ) (A : H) (ha : A =ᵐ[volume] W)
    (B : H) (p : Block) (hb : ConstantOn B p) :
    discrepancy W p ≤ sSup (peakSet (A-B) p) := by
  obtain ⟨c,hc⟩ := hb
  have eq : errors W p c = peakSet (A-B) p := by
    ext x
    unfold errors peakSet
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun q => and_congr_right fun hq => ?_
    have hm : volume.real (region q) = volume.real q.1.val * volume.real q.2.val := by
      rw [region,Measure.volume_eq_prod,measureReal_prod_prod]
    have hi : inner ℝ (ind q) A = ∫ z in region q, W z := by
      rw [ind,L2.inner_indicatorConstLp_one]
      exact integral_congr_ae (ae_restrict_of_ae ha)
    rw [inner_sub_right,hc q hq,hi,hm]
  rw [← eq]
  refine csInf_le ?_ (Set.mem_range_self c)
  refine ⟨0,?_⟩
  rintro _ ⟨t,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨q,_,rfl⟩
  exact abs_nonneg _

theorem embed (W : I × I → ℝ) (hw : Measurable W) (hb : ∀ z, W z ∈ Set.Icc (0:ℝ) 1) :
    ∃ A : H, A =ᵐ[volume] W ∧ ‖A‖ ≤ 1 := by
  have h : MemLp W 2 volume := MemLp.of_bound hw.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]; exact (hb z).2)
  let A := h.toLp W
  refine ⟨A,h.coeFn_toLp,?_⟩
  suffices ‖A‖ ^ 2 ≤ 1 by nlinarith
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ ≤ ∫ _ : I × I, (1 : ℝ) := by
      apply integral_mono_ae (L2.integrable_inner _ _) (integrable_const _)
      filter_upwards [h.coeFn_toLp] with z hz
      change inner ℝ (h.toLp W z) (h.toLp W z) ≤ 1
      rw [Real.inner_apply,hz]
      exact (mul_le_of_le_one_right (hb z).1 (hb z).2).trans (hb z).2
    _ = _ := by simp

theorem theorem13 (W : I × I → ℝ) (hw : Measurable W) (hb : ∀ z, W z ∈ Set.Icc (0:ℝ) 1)
    {e : ℝ} (he : 0 < e) :
    ∃ P : Finset Cell, IsPartition P ∧ P.card ≤ tower (4 * rounds e) ∧
      ∑ p ∈ P ×ˢ P, discrepancy W p ≤ e := by
  obtain ⟨A,ha,hn⟩ := embed W hw hb
  obtain ⟨k,hk,B,hB,h⟩ := theorem12 atoms A he (demand 1)
  obtain ⟨P,hp,hc,hd⟩ := extract hB
  refine ⟨P,hp,?_,?_⟩
  · apply le_trans (hc.trans (Nat.pow_le_pow_right (by decide) hk))
    simpa using tower_steps (m := 1) (a := 0) le_rfl (rounds e)
  · have hk' : (P ×ˢ P).card ≤ demand 1 k := by
      simpa [demand,sq] using Nat.mul_le_mul hc hc
    exact (sum_le_sum (fun p h' => compare W A ha B p (hd p h'))).trans
      ((orthogonal _ _ _ (regions_disjoint hp) hk').trans
        (h.trans (mul_le_of_le_one_right he.le hn)))
end Notes.ContinuousCase
