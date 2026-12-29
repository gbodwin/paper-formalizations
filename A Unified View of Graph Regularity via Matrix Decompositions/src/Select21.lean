import Mean21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

variable (U W : Family I V) (a : I → ℝ)
def eval (f g : V → ℝ) := ∑ i, a i * dot (U.u i) f * dot (W.u i) g
def cross (x y u v : ℝ) := (x*v+u*y+x*y)/3
def mid (i : I) (f g : V → ℝ) := eval U W a f g -
  a i * cross (dot (U.u i) f) (dot (W.u i) g) (E f) (E g)
def initial (c : ℝ) (f g : V → ℝ) := c * E f * E g + eval U W a f g

theorem bound {t : ℝ} (h : ∀ i, |a i| ≤ t) (f g : V → ℝ) :
    |eval U W a f g| ≤ t * (power U f + power W g)/2 := by
  rw [eval,power,power,← sum_add_distrib,mul_sum,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  generalize dot (U.u i) f = x
  generalize dot (W.u i) g = y
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (sq_nonneg (|x|-|y|)) ((abs_nonneg _).trans (h i))
  rw [sub_sq,sq_abs,sq_abs] at h1
  linarith only [h1,mul_le_mul_of_nonneg_right (h i) (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

theorem bestFull [Nonempty V] {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |a i| ≤ c)
    {f g : V → ℝ} (hf : Test f) (hg : Test g) : |initial U W a c f g| ≤ c := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc (Enn hf.1)) (Enn hg.1))]
  linarith only [bound U W a h f g,mul_le_mul_of_nonneg_left (bessel U hf) hc,
    mul_le_mul_of_nonneg_left (bessel W hg) hc,mul_nonneg hc (sq_nonneg (E f-E g))]

theorem bestFirst {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, |a i| ≤ t)
    {f g : V → ℝ} (hf : Test f) (hg : Test g) : |eval U W a f g| ≤ t/2 := by
  linarith only [bound U W a h f g,mul_le_mul_of_nonneg_left (half U hf) ht,
    mul_le_mul_of_nonneg_left (half W hg) ht]

theorem algebra (x y u v : ℝ) :
    |x*y-cross x y u v| ≤ (3*(x^2+y^2)+u^2+v^2)/6 := by
  unfold cross
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (x+y),sq_nonneg (u-y),sq_nonneg (v-x)]
  · linarith only [sq_nonneg (x-y),sq_nonneg (u+y),sq_nonneg (v+x)]

theorem bestSecond [Nonempty V] (i : I) (ht : 0 ≤ a i) (h : ∀ j, |a j| ≤ a i)
    {f g : V → ℝ} (hf : Test f) (hg : Test g) : |mid U W a i f g| ≤ 2*a i/3 := by
  let x := fun j => dot (U.u j) f
  let y := fun j => dot (W.u j) g
  have raw : |∑ j ∈ univ.erase i, a j * x j * y j| ≤
      a i * (power U f + power W g - (x i ^ 2+y i ^ 2))/2 := by
    have e : power U f + power W g = ∑ j, (x j ^ 2+y j ^ 2) := by rw [sum_add_distrib]; rfl
    rw [e,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left,mul_sum,sum_div]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_mul]
    have l := mul_le_mul_of_nonneg_left (sq_nonneg (|x j|-|y j|)) ht
    rw [sub_sq,sq_abs,sq_abs] at l
    linarith only [l,mul_le_mul_of_nonneg_right (h j) (mul_nonneg (abs_nonneg (x j)) (abs_nonneg (y j)))]
  have e : mid U W a i f g = a i * (x i * y i - cross (x i) (y i) (E f) (E g)) +
      ∑ j ∈ univ.erase i, a j * x j * y j := by
    change (∑ j, a j * x j * y j) - a i * _ = _
    rw [← add_sum_erase _ _ (mem_univ i)]
    unfold x y
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht]
  apply (add_le_add (mul_le_mul_of_nonneg_left (algebra _ _ _ _) ht) raw).trans
  linarith only [mul_le_mul_of_nonneg_left (bessel U hf) ht,
    mul_le_mul_of_nonneg_left (bessel W hg) ht,
    mul_le_mul_of_nonneg_left (half U hf) ht,mul_le_mul_of_nonneg_left (half W hg) ht]

theorem onBand (i : I) (s t : ℝ) :
    eval U W a (band (U.u i) s) (band (W.u i) t) = a i * (s/2)*(t/2) := by
  simp [eval,band_dot]
theorem onFull : eval U W a (fun _ => 1) (fun _ => 1) = 0 := by
  simp [eval,dot,zeroMean]
theorem onMid [Nonempty V] (i : I) (t : ℝ) :
    mid U W a i (band (U.u i) t) (band (W.u i) t) = a i * (t^2-t)/6 := by
  simp only [mid,onBand,band_dot,ite_true,band_mean,cross]
  ring
end Greedy
