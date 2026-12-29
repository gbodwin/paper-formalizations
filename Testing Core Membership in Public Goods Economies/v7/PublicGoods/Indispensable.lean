import PublicGoods.ThreeBlock
import PublicGoods.Residual
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Counterexamples.Trap
open Economy

theorem unique_max {x : V} (hx : x ∈ Box) (h : game.u 1 2 ≤ game.u x 2) : x = 1 := by
  by_contra hh
  apply h.not_gt
  have hm := mass_strict (lt_of_le_of_ne hx.2 hh)
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (add_lt_add_right hm 15)
    (kink_mono (sub_le_sub_right hx.2 1))) (by norm_num : (0:ℝ) < 18)

theorem pareto : game.Pareto 1 := by
  intro x hx hg
  exact hg.ne (congrArg game.u (unique_max hx (hg.le 2)).symm)

theorem stage3 : game.Opt 1 (game.u 1) 1 ∧
    ∀ x, game.Opt 1 (game.u 1) x → x = 1 := by
  have hz : 0 ≤ game.gain (game.u 1) 1 := by
    apply (Finset.le_inf'_iff _ _).mpr; simp
  refine ⟨⟨⟨zero_le_one,le_rfl⟩,?_⟩,?_⟩
  · intro y hy
    apply (game.gain_le _ _ 2).trans
    apply le_trans _ hz
    apply sub_nonpos.mpr
    exact le_of_not_gt fun h => h.ne (congrArg (fun z => game.u z 2) (unique_max hy h.le).symm)
  intro y hy
  exact unique_max hy.1 (sub_nonneg.mp ((hz.trans (hy.2 ⟨zero_le_one,le_rfl⟩)).trans
    (game.gain_le _ _ 2)))

def together : V := fun i => if i = 2 then 0 else 1/3
def partners : Set (Fin 3) := {i | i ≠ 2}

theorem joint : game.Blocks 1 partners together := by
  refine ⟨⟨0,by norm_num [partners]⟩,?_,?_,?_⟩
  · constructor <;> intro i <;> fin_cases i <;> norm_num [together]
  · intro j hj
    exact ite_eq_left (not_not.mp hj)
  intro i hi
  fin_cases i
  · norm_num [game,pay,together,pair]
  · norm_num [game,pay,together,pair]
  exact (hi rfl).elim

theorem indispensable {C : Set (Fin 3)} {b : V} (hb : game.Blocks 1 C b) :
    0 < b 0 ∧ 0 < b 1 ∧ b 2 = 0 := by
  have h2 : 2 ∉ C := fun h =>
    (hb.2.2.2 2 h).ne (congrArg (fun z => game.u z 2) (unique_max hb.2.1 (hb.2.2.2 2 h).le).symm)
  have he := hb.2.2.1 2 h2
  have h0 (h : 0 ∈ C) : 0 < b 1 := by
    have hh := hb.2.2.2 0 h
    norm_num [game,pay,pair,he] at hh
    linarith [sq_nonneg (3*b 0-1)]
  have h1 (h : 1 ∈ C) : 0 < b 0 := by
    have hh := hb.2.2.2 1 h
    norm_num [game,pay,pair,he] at hh
    linarith [sq_nonneg (3*b 1-1)]
  obtain ⟨i,hi⟩ := hb.1
  have hc (i) (hi : 0 < b i) : i ∈ C := by
    by_contra hn
    exact hi.ne (hb.2.2.1 _ hn).symm
  fin_cases i
  · exact ⟨h1 (hc 1 (h0 hi)),h0 hi,he⟩
  · exact ⟨h1 hi,h0 (hc 0 (h1 hi)),he⟩
  exact (h2 hi).elim

theorem singleton_safe : game.IR 1 := by
  intro i b hb
  obtain ⟨h0,h1,_⟩ := indispensable hb
  by_cases hi : i = 0
  · subst i; exact h1.ne (hb.2.2.1 1 (by decide)).symm
  exact h0.ne (hb.2.2.1 0 (by simpa using Ne.symm hi)).symm

theorem correct_hit {p : Price (Fin 3)} {v : V} (hp : game.Multiplier 1 p 0)
    (hv : v ∈ LP 1 p 0) (hm : IsMaxOn mass (LP 1 p 0) v) :
    ∀ i, v i = 1 ↔ i = 2 := by
  have hpr := multiplier_price hp
  have he (j : Fin 3) (hj : v j = 1) : j = 2 := by
    have hz := lemma21 hpr ⟨zero_le_one,le_rfl⟩ hv (i := j) hj (b := together)
      joint.2.1 (fun i hi => joint.2.2.2 i (fun h => by simp [together,h] at hi))
    by_contra hn
    norm_num [together,hn] at hz
  obtain ⟨j,hj⟩ := hits_even_zero hpr hv hm
  exact fun i => ⟨he i,fun h => by rw [h,← he j hj]; exact hj⟩

end PublicGoods.Counterexamples.Trap

