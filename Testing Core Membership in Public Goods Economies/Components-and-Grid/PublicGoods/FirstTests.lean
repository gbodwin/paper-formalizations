import PublicGoods.Frontier
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.SignTest
open Economy
variable {ι : Type} [Fintype ι] [Nonempty ι] {E : Economy ι} {a v w : Vec ι}

/-- For the negative test write the candidate as -v with v in the same simplex. -/
def simplex (ι : Type) [Fintype ι] := {v : Vec ι | 0 ≤ v ∧ mass v = 1}
def low (E : Economy ι) (a v : Vec ι) :=
  Finset.univ.inf' Finset.univ_nonempty (E.du a v)

omit [Nonempty ι] in
theorem compact : IsCompact (simplex ι) := by
  have hh : IsClosed (simplex ι) := isClosed_Ici.inter (isClosed_eq mass_cont continuous_const)
  apply (isCompact_Icc : IsCompact (Box (ι := ι))).of_isClosed_subset hh
  rintro x ⟨hx,he⟩
  refine ⟨hx,fun i => ?_⟩
  change x i ≤ 1
  rw [← he]
  exact Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)

theorem normalize (hv : Positive v) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ simplex ι := by
  have ht : 0 < mass v := by simpa using mass_strict (positive_lt hv)
  refine ⟨(mass v)⁻¹,inv_pos.mpr ht,smul_nonneg (inv_pos.mpr ht).le (positive_lt hv).le,?_⟩
  simp only [mass,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact inv_mul_cancel₀ ht.ne'

theorem low_pos : 0 < low E a v ↔ Positive (E.du a v) := by
  simp [low,Finset.lt_inf'_iff,Positive]

theorem tests (E : Economy ι) (ha : Inside a) :
    (∃ v ∈ simplex ι, IsMaxOn (low E a) (simplex ι) v) ∧
    (∃ w ∈ simplex ι, IsMaxOn (fun z => low E a (-z)) (simplex ι) w) := by
  have h : Continuous (low E a) := by
    have hc := Continuous.finset_inf' (f := fun i z => E.du a z i)
      Finset.univ_nonempty (fun i _ => (continuous_apply i).comp (E.du_cont ha))
    convert hc using 1
    ext z
    simp [low,Finset.inf'_apply]
  obtain ⟨_,_,hm⟩ := normalize (v := (1 : Vec ι)) (fun _ => zero_lt_one)
  exact ⟨compact.exists_isMaxOn ⟨_,hm⟩ h.continuousOn,
    compact.exists_isMaxOn ⟨_,hm⟩ (h.comp continuous_neg).continuousOn⟩

theorem correct (ha : Inside a)
    (hv : IsMaxOn (low E a) (simplex ι) v)
    (hw : IsMaxOn (fun z => low E a (-z)) (simplex ι) w) :
    ¬ E.Pareto a ↔ 0 < low E a v ∨ 0 < low E a (-w) := by
  constructor
  · intro hp
    rcases (E.lemma12 ha).1 with ⟨x,_,hx,_,hg,_⟩|hm|⟨_,y,_,hy,_,hg⟩
    · obtain ⟨t,ht,hs⟩ := normalize hx
      apply Or.inl
      apply lt_of_lt_of_le _ (hv hs)
      apply low_pos.mpr
      intro i
      rw [E.du_scale ha _ ht]
      exact mul_pos ht (hg i)
    · exact (hp ((E.lemma13 ha).mp hm)).elim
    obtain ⟨t,ht,hs⟩ := normalize hy
    apply Or.inr
    apply lt_of_lt_of_le _ (hw hs)
    apply low_pos.mpr
    intro i
    rw [← smul_neg,E.du_scale ha _ ht]
    exact mul_pos ht (hg i)
  rintro (hg|hg) hp
  · exact improvement ha (low_pos.mp hg) hp.weak
  exact improvement ha (low_pos.mp hg) hp.weak
end PublicGoods.SignTest
