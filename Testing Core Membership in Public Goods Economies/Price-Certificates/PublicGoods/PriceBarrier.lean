import PublicGoods.Identical
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Twin
open ValueBarrier
variable {d : ℝ} {y : V} {p : Price A}

theorem weighted (hd : bounded d) (hp : p ∈ (game d hd).Prices a) (hy : y ∈ Icc 0 a) :
    (f d (gap y) - (y 0 - 1/2)^2) * p (diag 0) ≤ gap y * p (diag 1) := by
  have h := Economy.row_bound hp a_box.1 0 hy
  have k := Economy.row_bound hp a_box.1 1 hy
  have he := flow_sum p (a-y)
  rw [Fin.sum_univ_two] at he
  simp only [game,center hd] at h k
  norm_num [u] at h k
  linarith

def base := game 0 (by norm_num [bounded])

theorem disjoint (hd : bounded d) (h : 0 < d) (hp : p ∈ base.Prices a)
    (hq : p ∈ (game d hd).Prices a) : False := by
  let r := d/4
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by unfold r; linarith [hd.2]
  let y : V := fun i => if i = 0 then 1/2-r else 1/2
  let z : V := fun i => if i = 1 then 1/2-r else 1/2
  have hy : y ∈ Icc 0 a := by
    constructor <;> intro i <;> simp only [y,a,Pi.zero_apply] <;> split <;> linarith
  have hz : z ∈ Icc 0 a := by
    constructor <;> intro i <;> simp only [z,a,Pi.zero_apply] <;> split <;> linarith
  have hh := weighted hd hq hy
  have hb := weighted (d := 0) (by norm_num [bounded]) hp hz
  have hgap : gap y = r := by norm_num [gap,y]
  have hgap' : gap z = -r := by norm_num [gap,z]
  have ha : arc d r = d*r := by
    rw [arc,ite_eq_left (by unfold r;constructor <;> linarith),
      min_eq_left (by unfold r;nlinarith)]
  rw [hgap,f,ha] at hh
  rw [hgap',f,outside (abs_nonneg _)] at hb
  norm_num [y,z] at hh hb
  have hl : (6 + d - r)*p (diag 0) ≤ p (diag 1) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh]
  have hu : p (diag 1) ≤ (6 + r)*p (diag 0) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hb]
  have h0 : 0 ≤ p (diag 0) := by
    rw [← map_zero p]
    apply Economy.price_mono hp
    intro i j
    simp only [diag,Pi.zero_apply]
    split <;> norm_num
  have h1 : p (diag 0) = 0 := by
    apply le_antisymm _ h0
    by_contra! hn
    exact (mul_lt_mul_of_pos_right (show 6+r < 6+d-r by unfold r;linarith) hn).not_ge
      (hl.trans hu)
  rw [h1,mul_zero] at hl hu
  obtain ⟨i,hi⟩ := Economy.active_price hp a_pos
  fin_cases i
  · exact hi h1
  exact hi (le_antisymm hu hl)

theorem agree (S : Finset V) : ∃ d, ∃ hd : bounded d, 0 < d ∧
    ∀ y ∈ S, base.u y = (game d hd).u y := by
  classical
  have hn : ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧ ∀ y ∈ S, gap y = 0 ∨ d ≤ |gap y| := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1/2,by norm_num,le_rfl,by simp⟩
    | @insert z T _ ih =>
      obtain ⟨r,hr,hr',ht⟩ := ih
      by_cases h : gap z = 0
      · refine ⟨r,hr,hr',?_⟩
        simpa [h] using ht
      refine ⟨min r |gap z|,lt_min hr (abs_pos.mpr h),(min_le_left _ _).trans hr',?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he|he
      · subst y;exact Or.inr (min_le_right _ _)
      exact (ht y he).imp_right fun hb => (min_le_left _ _).trans hb
  obtain ⟨d,hd,hu,hs⟩ := hn
  refine ⟨d,⟨hd.le,hu⟩,hd,fun y hy => ?_⟩
  have ha : arc d (gap y) = arc 0 (gap y) := by
    rw [outside (abs_nonneg _)]
    rcases hs y hy with h|h
    · simp [h,arc,hd.le]
    exact outside h
  ext i
  simp only [base,game,u,f,ha]

/-- Even knowing both primal solutions and core status does not make a finite
sample of utility values sufficient to certify *any* supporting price. -/
theorem obstruction :
    Shared base ∧ ∀ S : Finset V, ∃ E : Economy A,
      Shared E ∧ (∀ y ∈ S, base.u y = E.u y) ∧
      ∀ p ∈ base.Prices a, p ∉ E.Prices a := by
  refine ⟨common _,fun S => ?_⟩
  obtain ⟨d,hd,hh,hs⟩ := agree S
  exact ⟨_,common hd,hs,fun _ hp => disjoint hd hh hp⟩

end PublicGoods.Twin
