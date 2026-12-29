import Notes.Limit
noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Filter Set
open scoped Classical unitInterval Topology

theorem signed_maximum (R : H) (p : Block) :
    ∃ q, Sub q p ∧ ∀ r, Sub r p → inner ℝ (ind r) R ≤ inner ℝ (ind q) R := by
  let D := {y : ℝ | ∃ q, Sub q p ∧ inner ℝ (ind q) R = y}
  have hd : D.Nonempty := ⟨_,p,⟨Subset.rfl,Subset.rfl⟩,rfl⟩
  have hb : BddAbove D := by
    refine ⟨‖R‖,?_⟩
    rintro _ ⟨q,_,rfl⟩
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ind_bound _))
  obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sSup hd hb
  change ∀ n, ∃ q, Sub q p ∧ inner ℝ (ind q) R = u n at hm
  choose q hq he using hm
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) := (q n).1.val
  let t (n : ℕ) := (q n).2.val
  have eq (n : ℕ) : value R p (s n) (t n) = u n := by
    have hst : subbox p (s n) (t n) = q n := by
      apply Prod.ext
      · exact Subtype.ext ((cap_val _ (q n).1.property).trans
          (inter_eq_self_of_subset_left (hq n).1))
      · exact Subtype.ext ((cap_val _ (q n).2.property).trans
          (inter_eq_self_of_subset_left (hq n).2))
    rw [value,hst,he n]
  obtain ⟨f,hf,hl⟩ := uniform_limit U p t R
  obtain ⟨a,_,ha⟩ := hf.maximizer
  obtain ⟨b,_,hc⟩ := (right_regular R p a).maximizer
  refine ⟨subbox p a b,⟨cap_sub _ _,cap_sub _ _⟩,fun r hr => ?_⟩
  apply le_trans (le_csSup hb (show inner ℝ (ind r) R ∈ D from ⟨r,hr,rfl⟩))
  change sSup D ≤ value R p a b
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hu.mono_left (Ultrafilter.of_le _))
  filter_upwards [hl (ε/2) (half_pos hε)] with n hn
  have h1 := (abs_le.mp (hn (s n))).2
  have h2 := (abs_le.mp (hn a)).1
  rw [eq] at h1
  linarith [ha (s n) (q n).1.property,hc (t n) (q n).2.property]

theorem maximum (R : H) (p : Block) : IsGreatest (peakSet R p) (sSup (peakSet R p)) := by
  obtain ⟨q,hq,h⟩ := signed_maximum R p
  obtain ⟨r,hr,h'⟩ := signed_maximum (-R) p
  let a := |inner ℝ (ind q) R|
  let b := |inner ℝ (ind r) R|
  have hm : IsGreatest (peakSet R p) (max a b) := by
    constructor
    · rcases max_choice a b with he | he
      · exact ⟨q,hq,he⟩
      · exact ⟨r,hr,he⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hn := h' z hz
      rw [inner_neg_right,inner_neg_right] at hn
      apply abs_le.mpr
      exact ⟨neg_le.mp (hn.trans ((neg_le_abs _).trans (le_max_right a b))),
        (h z hz).trans ((le_abs_self _).trans (le_max_left a b))⟩
  exact hm.csSup_eq.symm ▸ hm

theorem graphon_extrema (W : I × I → ℝ) (hw : Measurable W) (hb : ∀ z, W z ∈ Set.Icc (0:ℝ) 1)
    (p : Block) :
    (∀ c, IsGreatest (errors W p c) (objective W p c)) ∧
    IsLeast (Set.range (objective W p)) (discrepancy W p) := by
  obtain ⟨A,ha,_⟩ := embed W hw hb
  obtain ⟨c,hc⟩ := objective_minimum W p hw hb
  constructor
  · intro d
    rw [objective,error_equiv W p A ha]
    exact maximum _ _
  · refine ⟨⟨c,hc⟩,?_⟩
    rintro _ ⟨t,rfl⟩
    refine csInf_le ?_ (Set.mem_range_self t)
    refine ⟨0,?_⟩
    rintro _ ⟨d,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨q,_,rfl⟩
    exact abs_nonneg _

end Notes.ContinuousCase
