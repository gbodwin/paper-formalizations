import PublicGoods.Twin
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Twin
open ValueBarrier
variable {d : ℝ} {y : V}

theorem no_raise (hd : bounded d) (ht : gap y ≤ 0) :
    u d y 0 ≤ 1/2 ∧ (1/2 ≤ u d y 0 → y = a) := by
  have h := (affine_bounds hd.1 (gap y)).1
  have hn := mul_nonpos_of_nonneg_of_nonpos hd.1 ht
  have hq := sq_nonneg (y 0 - 1/2)
  simp only [u,↓reduceIte,f]
  refine ⟨by linarith,fun he => ?_⟩
  have hh : gap y = 0 := by linarith
  have hy : y 0 = 1/2 := by nlinarith
  unfold gap at hh
  ext i
  fin_cases i <;> norm_num [a] <;> linarith

theorem unique (hd : bounded d) (hu : (game d hd).u a ≤ (game d hd).u y) : y = a := by
  have h : u d a 1 ≤ u d y 1 := hu 1
  rw [center hd] at h
  norm_num [u] at h
  exact (no_raise hd (by linarith : gap y ≤ 0)).2 ((center hd 0).ge.trans (hu 0))

theorem stable (hd : bounded d) : (game d hd).Core a := by
  rintro C y ⟨⟨i,hi⟩,hy,hs,hg⟩
  by_cases ht : gap y ≤ 0
  · by_cases h0 : (0 : A) ∈ C
    · exact (hg 0 h0).not_ge ((no_raise hd ht).1.trans (center hd 0).ge)
    have hh := hs 0 h0
    have hy1 : 0 ≤ y 1 := hy.1 1
    have hi1 : i = 1 := by fin_cases i;exact (h0 hi).elim;rfl
    subst i
    have hu : u d a 1 < u d y 1 := hg 1 hi
    rw [center hd] at hu
    norm_num [u,gap,hh] at hu
    linarith
  have h1 : (1 : A) ∈ C := by
    by_contra hc
    have h0 : 0 ≤ y 0 := hy.1 0
    unfold gap at ht
    exact ht (by linarith [hs 1 hc])
  have hu : u d a 1 < u d y 1 := hg 1 h1
  rw [center hd] at hu
  norm_num [u] at hu
  linarith

/-- Data known on entering the dual request, including the complete primal solution. -/
def Shared (E : Economy A) :=
  E.Core a ∧ E.Pareto a ∧ E.u a = (fun _ => 1/2) ∧
  (∀ c ∈ Box, a ≤ c → ∀ z, E.Opt c (E.u a) z ↔ z = a) ∧
  (∀ w, w ∈ E.Primal a ∧ IsMaxOn Prod.snd (E.Primal a) w ↔
      w = ((fun _ => a),0)) ∧ ∃ p, E.Multiplier a p 0

theorem common (hd : bounded d) : Shared (game d hd) := by
  let E := game d hd
  have hn : ∀ y ∈ Icc 0 a, ¬ ∀ i, E.u a i < E.u y i := fun y hy =>
    (stable hd).weak y ⟨hy.1,hy.2.trans a_box.2⟩
  have hpr := Economy.primal_zero (E := E) a_box hn
  refine ⟨stable hd,?_,funext (center hd),?_,?_,Economy.multiplier_exists a_box hn⟩
  · intro y _ h
    exact h.ne (congrArg E.u (unique hd h.le).symm)
  · intro c hc ha z
    have hm : a ∈ Icc 0 c := ⟨a_box.1,ha⟩
    have hg : 0 ≤ E.gain (E.u a) a := by
      apply (Finset.le_inf'_iff _ _).mpr
      simp
    constructor
    · intro ho
      exact unique hd fun i => sub_nonneg.mp (hg.trans
        ((show E.gain (E.u a) a ≤ E.gain (E.u a) z from ho.2 hm).trans (E.gain_le _ z i)))
    rintro rfl
    exact ⟨hm,fun y hy => le_trans (le_of_not_gt fun hh =>
      (stable hd).weak y ⟨hy.1,hy.2.trans hc.2⟩
        (fun i => sub_pos.mp (Economy.gain_lt.mp hh i))) hg⟩
  intro w
  refine ⟨?_,fun he => he.symm ▸ hpr⟩
  rintro ⟨hw,hmax⟩
  have hz : w.2 = 0 := le_antisymm (hpr.2 hw) (hmax hpr.1)
  let y : V := fun i => w.1 i i
  have hy : y ∈ Box := ⟨fun i => (hw.1 i).1 i,fun i => ((hw.1 i).2 i).trans (a_box.2 i)⟩
  have hbox (i : A) : w.1 i ∈ Box := ⟨(hw.1 i).1,(hw.1 i).2.trans a_box.2⟩
  have hi (i : A) : E.u a i ≤ E.u (w.1 i) i := by
    have h := hw.2 i i
    rw [hz] at h
    exact sub_nonneg.mp (by simpa [Economy.margin] using h)
  have hl (i : A) : w.1 i ≤ y := by
    intro j
    by_cases h : i = j
    · subst j;exact le_rfl
    have hh := hw.2 i j
    rw [hz] at hh
    exact sub_nonneg.mp (by simpa [Economy.margin,h,y] using hh)
  have hya : y = a := unique hd (fun i => (hi i).trans
    (E.own_mono (hbox i) hy (hl i) i rfl))
  refine Prod.ext (funext fun i => ?_) hz
  exact (eq_of_le_of_not_lt (hl i) (fun h =>
    (E.ext (hbox i) hy h i rfl).not_ge (hya.symm ▸ hi i))).trans hya

end PublicGoods.Twin
