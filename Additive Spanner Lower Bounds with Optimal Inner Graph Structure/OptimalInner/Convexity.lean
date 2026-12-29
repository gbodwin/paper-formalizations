import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 4.1. Both axes are independent. The result permits arbitrary subsets
of the real interval, so it applies to the integer sets and to restricted stripes.
We keep the four signs in the published definition of W' unchanged. -/

namespace OptimalInner.Geometry
noncomputable section
abbrev Vec := ℝ × ℝ × ℝ

def X (u : ℝ) : Vec := (u, 0, u^2)
def Y (v : ℝ) : Vec := (0, v, v^2)
def W (A B : Set ℝ) : Set Vec :=
  {p | ∃ x ∈ A, ∃ y ∈ B, X x + Y y = p}
def signed (A B : Set ℝ) : Set Vec :=
  {p | ∃ u ∈ A, ∃ v ∈ B, p = X u + Y v ∨ p = -(X u + Y v) ∨
      p = X u - Y v ∨ p = Y v - X u}

def score (x y : ℝ) : Vec →ₗ[ℝ] ℝ where
  toFun p := 2 * x * p.1 + 2 * y * p.2.1 - p.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem score_X (x y u : ℝ) : score x y (X u) = u * (2*x-u) := by
  change 2*x*u + 2*y*0 - u^2 = _
  ring

@[simp] theorem score_Y (x y v : ℝ) : score x y (Y v) = v * (2*y-v) := by
  change 2*x*0 + 2*y*v - v^2 = _
  ring

theorem cap (x u : ℝ) : u * (2*x-u) ≤ x^2 :=
  by nlinarith [sq_nonneg (u-x)]

theorem cap_strict (x u : ℝ) (h : u ≠ x) : u * (2*x-u) < x^2 :=
  by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

theorem expose {r x y : ℝ} (hr : 0 < r)
    (hx : x ∈ Set.Icc (r/2) r) (hy : y ∈ Set.Icc (r/2) r)
    {p : Vec} (hp : p ∈ signed (Set.Icc (r/2) r) (Set.Icc (r/2) r)) :
    score x y p < score x y (X x + Y y) ∨ p = X x + Y y := by
  rcases hp with ⟨u, hu, v, hv, h⟩
  have hux : 0 ≤ u * (2*x-u) :=
    mul_nonneg (by linarith [hu.1]) (by linarith [hx.1, hu.2])
  have hvy : 0 ≤ v * (2*y-v) :=
    mul_nonneg (by linarith [hv.1]) (by linarith [hy.1, hv.2])
  have px : 0 < x^2 := sq_pos_of_pos (by linarith [hx.1])
  have py : 0 < y^2 := sq_pos_of_pos (by linarith [hy.1])
  rcases h with rfl | rfl | rfl | rfl
  · by_cases e : u = x
    · by_cases f : v = y
      · right; rw [e, f]
      · left; simp only [map_add, score_X, score_Y]; nlinarith [cap x u, cap_strict y v f]
    · left; simp only [map_add, score_X, score_Y]; nlinarith [cap_strict x u e, cap y v]
  · left; simp only [map_neg, map_add, score_X, score_Y]; nlinarith
  · left; simp only [map_sub, map_add, score_X, score_Y]; nlinarith [cap x u]
  · left; simp only [map_sub, map_add, score_X, score_Y]; nlinarith [cap y v]

/-- A unique maximizer on the generators remains unique on their entire hull. -/
theorem extreme_of_score {S : Set Vec} {p : Vec} (f : Vec →ₗ[ℝ] ℝ)
    (hp : p ∈ S) (h : ∀ z ∈ S, f z < f p ∨ z = p) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  let T := {z | f z < f p ∨ z = p}
  have C : Convex ℝ T := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change f (a • x + b • y) < f p ∨ a • x + b • y = p
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h₁ : f x ≤ f p := by rcases hx with hx | rfl; exact hx.le; exact le_rfl
    have h₂ : f y ≤ f p := by rcases hy with hy | rfl; exact hy.le; exact le_rfl
    have he : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
    rcases hx with hx | rfl
    · left; linarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left h₂ hb.le]
    rcases hy with hy | rfl
    · left; linarith [mul_lt_mul_of_pos_left hy hb]
    · right; rw [← add_smul, hab, one_smul]
  have bound : convexHull ℝ S ⊆ T := convexHull_min (fun z hz => h z hz) C
  refine ⟨subset_convexHull ℝ S hp, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, he⟩
  rcases bound hx with hx' | hx'
  · have h₂ : f y ≤ f p := by
      rcases bound hy with hy' | rfl
      · exact hy'.le
      · exact le_rfl
    have eq := congrArg f he
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at eq
    have hsum : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx' ha, mul_le_mul_of_nonneg_left h₂ hb.le]
  · exact hx'

/-- Lemma 4.3, including the restriction of the generators used in Claim 6.5. -/
theorem lemma_4_3 {r : ℝ} (hr : 0 < r) {A B : Set ℝ}
    (hA : A ⊆ Set.Icc (r/2) r) (hB : B ⊆ Set.Icc (r/2) r)
    {p : Vec} (hp : p ∈ W A B) :
    p ∈ (convexHull ℝ (signed A B)).extremePoints ℝ := by
  rcases hp with ⟨x, hx, y, hy, rfl⟩
  refine extreme_of_score (score x y) ⟨x, hx, y, hy, Or.inl rfl⟩ ?_
  rintro z ⟨u, hu, v, hv, h⟩
  exact expose hr (hA hx) (hB hy) ⟨u, hA hu, v, hB hv, h⟩

end
end OptimalInner.Geometry
