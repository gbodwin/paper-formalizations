import PublicGoods.Greatest
import PublicGoods.Frontier
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.AllDrops
abbrev A := Fin 3
abbrev V := Vec A
def k (i : A) : ℝ := if i = 0 then 16 else if i = 1 then 4 else 1
def a : V := fun _ => 1/32
def total (x : V) := 16*x 0 + 4*x 1 + x 2
def penalty (x : V) := (x 2 - 1/32)^2 / 4
def common (x : V) := 50 + total x - penalty x
def barrier (x : V) := 1 - 32 * min (x 0) (min (x 1) (x 2))
def bill (x : V) (i : A) := max (x i) (barrier x)
def u (x : V) (i : A) := (common x - 3*k i * bill x i)/80

theorem inside : Inside a := fun _ => by norm_num [a]
theorem bounds (i : A) : 1 ≤ k i ∧ k i ≤ 16 := by fin_cases i <;> norm_num [k]
theorem bill_range {x : V} (hx : x ∈ Box) (i : A) : 0 ≤ bill x i ∧ bill x i ≤ 1 := by
  refine ⟨(hx.1 i).trans (le_max_left _ _),max_le (hx.2 i) ?_⟩
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (le_min (hx.1 0) (le_min (hx.1 1) (hx.1 2))))

theorem common_strict {x y : V} (hx : x ∈ Box) (hy : y ∈ Box) (h : x < y) :
    common x < common y := by
  have hm : mass x < mass y := mass_strict h
  simp only [mass,Fin.sum_univ_three] at hm
  have ht : (y 2 - x 2) * (2 - y 2 - x 2) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr (h.le 2))
      (by linarith [show y 2 ≤ 1 from hy.2 2,show x 2 ≤ 1 from hx.2 2])
  unfold common total penalty
  linarith [h.le 0,h.le 1,h.le 2]

theorem bill_mix (x y : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r+s=1) (i : A) :
    bill (r • x + s • y) i ≤ r * bill x i + s * bill y i := by
  have hl (z : V) (j : A) : 1-32*z j ≤ bill z i := by
    apply le_trans _ (le_max_right _ _)
    unfold barrier
    have hm : min (z 0) (min (z 1) (z 2)) ≤ z j := by
      fin_cases j <;> norm_num
    linarith
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
  let z := r • x + s • y
  have hh (j : A) : 1 - 32 * z j ≤ r * bill x i + s * bill y i := by
    change 1 - 32*(r*x j + s*y j) ≤ _
    linarith [mul_le_mul_of_nonneg_left (hl x j) hr,mul_le_mul_of_nonneg_left (hl y j) hs]
  change 1 - 32 * min (z 0) (min (z 1) (z 2)) ≤ _
  rcases min_choice (z 0) (min (z 1) (z 2)) with he'|he'
  · rw [he'];exact hh 0
  rw [he']
  rcases min_choice (z 1) (z 2) with ha|ha
  · rw [ha];exact hh 1
  rw [ha];exact hh 2

theorem common_mix (x y : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r+s=1) : r * common x + s * common y ≤ common (r • x + s • y) := by
  have hh := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x 2-y 2))
  rw [show r = 1-s by linarith] at hh ⊢
  simp only [common,total,penalty,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith

def game : Economy A where
  u := u
  range := by
    intro x hx
    have hb : ∀ i, 0 ≤ x i := hx.1
    have hc : ∀ i, x i ≤ 1 := hx.2
    have hm : 49 ≤ common x ∧ common x ≤ 71 := by
      unfold common total penalty
      constructor <;> nlinarith [hb 0,hb 1,hb 2,hc 0,hc 1,hc 2,sq_nonneg (x 2-1/32)]
    have hk (i : A) : 0 ≤ k i * bill x i ∧ k i * bill x i ≤ 16 := by
      obtain ⟨h1,h2⟩ := bounds i
      obtain ⟨h3,h4⟩ := bill_range hx i
      exact ⟨mul_nonneg (by linarith) h3,
        (mul_le_of_le_one_right (by linarith : 0 ≤ k i) h4).trans h2⟩
    constructor <;> intro i <;> simp only [u,Pi.zero_apply,Pi.one_apply] <;>
      linarith [(hk i).1,(hk i).2]
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi;intro i
    simp only [u,common,total,penalty,bill,barrier]
    fun_prop
  ext := by
    intro x y hx hy h i hi
    have hh : bill y i ≤ bill x i := by
      unfold bill barrier
      rw [hi]
      exact max_le_max le_rfl (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (min_le_min (h.le 0) (min_le_min (h.le 1) (h.le 2)))
          (by norm_num : (0:ℝ) ≤ 32)) _)
    unfold u
    linarith [common_strict hx hy h,mul_le_mul_of_nonneg_left hh
      (show 0 ≤ k i by linarith [(bounds i).1])]
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs he
    simp only [u,smul_eq_mul]
    linarith [common_mix x y hr hs he,mul_le_mul_of_nonneg_left (bill_mix x y hr hs he i)
      (show 0 ≤ k i by linarith [(bounds i).1])]

theorem baseline (i : A) :
    game.u a i = (50 + 21/32 - 3*k i*(1/32))/80 := by
  norm_num [game,u,a,common,total,penalty,bill,barrier]

theorem ceiling (x : V) (i : A) :
    game.u x i ≤ (common x - 3*k i*x i)/80 := by
  change u _ _ ≤ _
  unfold u
  linarith [mul_le_mul_of_nonneg_left (show x i ≤ bill x i from le_max_left _ _)
    (show 0 ≤ k i by linarith [(bounds i).1])]

theorem unique {x : V} (h : game.u a ≤ game.u x) : x = a := by
  have hh (i : A) := (h i).trans (ceiling x i)
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  norm_num [baseline,k,common,total,penalty] at h0 h1 h2
  have hp : x 2 = 1/32 := by nlinarith
  ext i
  fin_cases i <;> norm_num [a] <;> nlinarith

theorem pareto : game.Pareto a := by
  intro x _ hx
  exact hx.ne (congrArg game.u (unique hx.le).symm)

theorem first : game.Opt a (game.u a) a ∧ ∀ y, game.Opt a (game.u a) y → y = a := by
  have he : a ∈ Icc 0 a := ⟨inside.box.1,le_refl a⟩
  have h : 0 ≤ game.gain (game.u a) a := by
    apply (Finset.le_inf'_iff _ _).mpr; simp
  refine ⟨⟨he,?_⟩,?_⟩
  · intro x hx
    refine le_trans (le_of_not_gt fun hg => ?_) h
    exact pareto.weak x ⟨hx.1,hx.2.trans inside.box.2⟩
      (fun i => sub_pos.mp (Economy.gain_lt.mp hg i))
  intro y hy
  exact unique fun i => sub_nonneg.mp ((h.trans (hy.2 he)).trans (game.gain_le _ _ i))
end PublicGoods.AllDrops
