import Notes.Graphon

noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Finset
open scoped Classical unitInterval

variable (W : I × I → ℝ) (p : Block)
def objective (c : ℝ) := sSup (errors W p c)

theorem error_equiv (A : H) (ha : A =ᵐ[volume] W) (c : ℝ) :
    errors W p c = peakSet (A - c • ind p) p := by
  ext x
  unfold errors peakSet
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  have hm : volume.real (region q) = volume.real q.1.val * volume.real q.2.val := by
    rw [region,Measure.volume_eq_prod,measureReal_prod_prod]
  have hi : inner ℝ (ind q) A = ∫ z in region q, W z := by
    rw [ind,L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae ha)
  rw [inner_sub_right,real_inner_smul_right,ind_dot,
    Set.inter_eq_self_of_subset_left (show region q ⊆ region p from Set.prod_mono hq.1 hq.2),hi,hm]

theorem objective_minimum (hw : Measurable W) (hb : ∀ z, W z ∈ Set.Icc (0:ℝ) 1) :
    ∃ c : ℝ, objective W p c = discrepancy W p := by
  obtain ⟨A,ha,_⟩ := embed W hw hb
  have bound (c : ℝ) : BddAbove (errors W p c) := by
    rw [error_equiv W p A ha c]
    exact peak_bound _ _
  have ne (c : ℝ) : (errors W p c).Nonempty := by
    rw [error_equiv W p A ha c]
    exact peak_nonempty _ _
  have dist (c d : ℝ) : objective W p c - objective W p d ≤ |c-d| := by
    rw [sub_le_iff_le_add,add_comm]
    refine csSup_le (ne c) ?_
    rintro _ ⟨q,hq,rfl⟩
    let m := volume.real q.1.val * volume.real q.2.val
    have hm : 0 ≤ m := mul_nonneg measureReal_nonneg measureReal_nonneg
    have hm' : m ≤ 1 := (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
      measureReal_le_one
    have hu : |(∫ z in region q, W z) - d*m| ≤ objective W p d :=
      le_csSup (bound d) ⟨q,hq,rfl⟩
    have hs : |d*m - c*m| ≤ |c-d| := by
      rw [← sub_mul,abs_mul,abs_of_nonneg hm,abs_sub_comm d c]
      exact mul_le_of_le_one_right (abs_nonneg _) hm'
    exact (abs_sub_le _ (d*m) _).trans (add_le_add hu hs)
  have hc : LipschitzWith 1 (objective W p) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
    exact ⟨dist c d,by rw [abs_sub_comm]; exact dist d c⟩
  suffices ∃ c, ∀ t, objective W p c ≤ objective W p t by
    obtain ⟨c,hc'⟩ := this
    refine ⟨c, le_antisymm (le_csInf (Set.range_nonempty _) ?_) (csInf_le ?_ (Set.mem_range_self c))⟩
    · rintro _ ⟨t,rfl⟩
      exact hc' t
    · exact ⟨_,by rintro _ ⟨t,rfl⟩; exact hc' t⟩
  let v := volume.real (region p)
  by_cases hv : v = 0
  · have hz : ind p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((ind_sq p).trans hv))
    exact ⟨0,fun t => by simp [objective,error_equiv W p A ha,hz]⟩
  have hv' : 0 < v := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
  let a := ∫ z in region p, W z
  let R := (|a| + objective W p 0)/v
  have h0 : 0 ≤ objective W p 0 := by
    apply Real.sSup_nonneg
    rintro _ ⟨q,_,rfl⟩
    exact abs_nonneg _
  have hr : 0 ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le,abs_zero]
    exact div_nonneg (add_nonneg (abs_nonneg _) h0) hv'.le
  obtain ⟨c,_,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hr⟩ hc.continuous.continuousOn
  refine ⟨c,fun t => ?_⟩
  by_cases ht : objective W p 0 ≤ objective W p t
  · exact (hmin hr).trans ht
  have hh : |a-t*v| ≤ objective W p t := by
    apply le_csSup (bound t)
    refine ⟨p,⟨Set.Subset.rfl,Set.Subset.rfl⟩,?_⟩
    unfold v
    rw [region,Measure.volume_eq_prod,measureReal_prod_prod]
    rfl
  apply hmin
  rw [Set.mem_Icc,← abs_le,le_div_iff₀ hv',← abs_of_pos hv',← abs_mul]
  have hi := abs_sub a (a-t*v)
  rw [sub_sub_cancel] at hi
  linarith

end Notes.ContinuousCase
