import Tiles22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type}

def amp (j : ℕ) : ℝ := (2:ℝ) ^ ((4/3:ℝ)^j)
def step (j : ℕ) : ℝ := amp j ^ (2/3:ℝ)
theorem pos (j : ℕ) : 0 < amp j := by unfold amp; positivity
theorem one_step (j : ℕ) : 1 ≤ step j :=
  one_le_rpow (one_le_rpow (by norm_num) (by positivity)) (by norm_num)
theorem mono_step (j : ℕ) : step j ≤ step (j+1) := by
  unfold step amp
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem next_amp (j : ℕ) : step j ^ 2 = amp (j+1) := by
  unfold step amp
  rw [← rpow_mul (by norm_num),← rpow_mul_natCast (by norm_num)]
  congr 1
  rw [pow_succ]
  push_cast
  ring
theorem cube_step (j : ℕ) : step j ^ 3 = amp j ^ 2 := by
  unfold step
  rw [← rpow_mul_natCast (pos j).le]
  norm_num

def high (a : U → ℝ) (b : V → ℝ) (j : ℕ) (p : U × V) :=
  step j ^ 2 ≤ a p.1 ∨ step j ^ 2 ≤ b p.2 ∨ (step j ≤ a p.1 ∧ step j ≤ b p.2)

theorem high_tiles (a : U → ℝ) (b : V → ℝ) (j : ℕ) :
    Tiles (high a b j) 3 := by
  let h := step j
  have e := Tiles.single (fun x => h^2 ≤ a x) (fun _ : V => True)
  have f := Tiles.single (fun x => ¬h^2 ≤ a x) (fun y => h^2 ≤ b y)
  have g := Tiles.single (fun x => ¬h^2 ≤ a x ∧ h ≤ a x) (fun y => ¬h^2 ≤ b y ∧ h ≤ b y)
  apply ((e.plus f (by intro; tauto)).plus g (by intro; tauto)).change
  intro p
  unfold high
  dsimp [h]
  tauto

theorem low_tiles (a : U → ℝ) (b : V → ℝ) (j : ℕ) :
    Tiles (fun p => ¬high a b j p) 2 := by
  let h := step j
  have e := Tiles.single (fun x => ¬h^2 ≤ a x ∧ ¬h ≤ a x) (fun y => ¬h^2 ≤ b y)
  have f := Tiles.single (fun x => ¬h^2 ≤ a x ∧ h ≤ a x) (fun y => ¬h^2 ≤ b y ∧ ¬h ≤ b y)
  apply (e.plus f (by intro; tauto)).change
  intro p
  unfold high
  dsimp [h]
  tauto

theorem nested (a : U → ℝ) (b : V → ℝ) (j : ℕ) (p : U × V)
    (e : high a b (j+1) p) : high a b j p := by
  have h := mono_step j
  have hh := pow_le_pow_left₀ (show 0 ≤ step j by linarith [one_step j]) h 2
  rcases e with e|e|e
  · exact .inl (hh.trans e)
  · exact .inr (.inl (hh.trans e))
  · exact .inr (.inr ⟨h.trans e.1,h.trans e.2⟩)

theorem low_entry {a : U → ℝ} {b : V → ℝ} (ha : ∀ x, 0 ≤ a x)
    {X : U × V → ℝ} {r : ℕ} (hr : 0 < r)
    (hx : ∀ x y, X (x,y)^2 ≤ r*a x*b y) (j : ℕ) (p : U × V)
    (h : ¬high a b j p) : |X p| < √r*amp j := by
  unfold high at h
  push Not at h
  have hj : 0 < step j := by linarith [one_step j]
  have hprod : a p.1 * b p.2 < step j ^ 3 := by
    rcases lt_or_ge (a p.1) (step j) with he|he
    · rw [show step j ^ 3 = step j * step j ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left h.2.1.le (ha _)).trans_lt (mul_lt_mul_of_pos_right he (by positivity))
    · rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left (h.2.2 he).le (ha _)).trans_lt (mul_lt_mul_of_pos_right h.1 hj)
  rw [cube_step] at hprod
  have := pos j
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  exact (hx p.1 p.2).trans_lt (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hprod (by positivity))

variable [Fintype I] [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}

theorem small_area (hu : Prob u) (hv : Prob v) {a : U → ℝ} {b : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (ea : ∑ x, u x*a x ≤ 1) (eb : ∑ y, v y*b y ≤ 1)
    {D : Region U V} (j : ℕ) (hd : ∀ p, D p → high a b j p) :
    amp (j+1)*area u v D ≤ 3 := by
  let f (x : U) (y : V) := a x + b y + a x*b y
  have h (x : U) (y : V) (e : D (x,y)) : amp (j+1) ≤ f x y := by
    rw [← next_amp]
    unfold f
    have hp := mul_nonneg (ha x) (hb y)
    rcases hd (x,y) e with he|he|he
    · linarith [hb y]
    · linarith [ha x]
    · have hh := mul_le_mul he.1 he.2 (by linarith [one_step j]) (ha x)
      dsimp at hh
      linarith [ha x,hb y]
  calc
    _ ≤ ∑ x, ∑ y, u x*v y*f x y := by
      rw [area,mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      have nn := mul_nonneg (hu.1 x) (hv.1 y)
      by_cases e : D (x,y)
      · simp only [e]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (h x y e) nn
      · simp only [e,ite_false,mul_zero]
        exact mul_nonneg nn (add_nonneg (add_nonneg (ha x) (hb y)) (mul_nonneg (ha x) (hb y)))
    _ = (∑ x, u x*a x)*(∑ y, v y) + (∑ x, u x)*(∑ y, v y*b y) +
        (∑ x, u x*a x)*(∑ y, v y*b y) := by
      conv_rhs => simp only [sum_mul]
      simp only [mul_sum,← sum_add_distrib,f]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ 3 := by
      rw [hu.2,hv.2]
      have nn := sum_nonneg (s := univ) (fun y _ => mul_nonneg (hv.1 y) (hb y))
      linarith [mul_le_mul ea eb nn zero_le_one]
end Wrap
