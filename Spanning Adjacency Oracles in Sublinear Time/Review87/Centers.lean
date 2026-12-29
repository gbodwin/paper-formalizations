import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! PDF p. 19. Tail for the *average* of a random number of sampled
degrees. The empty sample has average zero by the field convention. -/
namespace Spanning.Review87.Centers
open Finset Real
noncomputable section
variable {n : ℕ} {p y : ℝ}

theorem chord {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    exp x ≤ 1 + 7/4*x := by
  have t := Real.exp_bound' hx h (n:=4) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at t
  have b (k : ℕ) : x^(k+1) ≤ x := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hx (pow_le_one₀ hx h)
  have h2 : x^2 ≤ x := b 1
  have h3 : x^3 ≤ x := b 2
  have h4 : x^4 ≤ x := b 3
  linarith only [t,h2,h3,h4,hx]

theorem tilt (hy : 0 ≤ y) (h : y ≤ 1) :
    (1 + 7/20*y) / exp y ≤ 1 - y/2 := by
  rw [div_le_iff₀ (exp_pos _)]
  have t := Real.sum_le_exp_of_nonneg hy 5
  norm_num [sum_range_succ,Nat.factorial] at t
  have b (k : ℕ) : y^(k+1) ≤ y := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hy (pow_le_one₀ hy h)
  have m := mul_le_mul_of_nonneg_left t (show 0 ≤ 1-y/2 by linarith)
  have h3 : y^3 ≤ y := b 2
  have h4 : y^4 ≤ y := b 3
  have h5 : y^5 ≤ y := b 4
  linarith only [m,h3,h4,h5,hy]

def bit (p : ℝ) (b : Bool) := if b then p else 1-p

def mass (p : ℝ) (a : Fin n → Bool) : ℝ := ∏ i, bit p (a i)

theorem total (n : ℕ) (p : ℝ) : ∑ a : Fin n → Bool, mass p a = 1 := by
  have u := Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ b => bit p b)
  unfold mass
  rw [← u]
  simp [bit]

theorem prob (hp : 0 ≤ p) (hu : p ≤ 1) (a : Fin n → Bool) : 0 ≤ mass p a := by
  apply prod_nonneg
  intro i _
  unfold bit
  split <;> linarith

def shift (x : Fin n → ℝ) (y : ℝ) (a : Fin n → Bool) :=
  ∑ i, if a i then x i-y else 0

theorem mgf (x : Fin n → ℝ) (p y : ℝ) :
    ∑ a : Fin n → Bool, mass p a * exp (shift x y a) =
      ∏ i, (1 + p*(exp (x i-y)-1)) := by
  let w := fun i b => bit p b * exp (if b then x i-y else 0)
  have u := Fintype.prod_sum (κ:=fun _ : Fin n => Bool) w
  unfold mass shift
  simp only [Real.exp_sum,← prod_mul_distrib]
  rw [← u]
  apply prod_congr rfl
  intro i _
  simp [w,bit]
  ring

theorem log_moment (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ 1)
    (hy : 0 ≤ y) (yu : y ≤ 1) (avg : 5 * ∑ i, x i ≤ n*y) :
    ∑ i, (exp (x i-y)-1) ≤ -(n*y)/2 := by
  have m := sum_le_sum (s:=univ) (fun i _ => chord (hx i) (h i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum] at m
  have z : ∑ i, exp (x i) ≤ (n:ℝ) * (1+7/20*y) := by linarith
  have d := div_le_div_of_nonneg_right z (exp_pos y).le
  rw [mul_div_assoc] at d
  have t := d.trans (mul_le_mul_of_nonneg_left (tilt hy yu) (Nat.cast_nonneg _))
  rw [div_eq_mul_inv] at t
  simp only [exp_sub,div_eq_mul_inv,sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  linarith

theorem exponential_bound (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ 1)
    (hy : 0 ≤ y) (yu : y ≤ 1) (avg : 5 * ∑ i, x i ≤ n*y)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∑ a : Fin n → Bool, mass p a * exp (shift x y a) ≤ exp (-(p*n*y)/2) := by
  rw [mgf]
  calc
    _ ≤ ∏ i, exp (p*(exp (x i-y)-1)) := by
      apply prod_le_prod₀
      · intro i _
        nlinarith [mul_nonneg hp (exp_nonneg (x i-y))]
      · intro i _
        rw [add_comm]
        exact add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum]
      exact exp_le_exp_of_le (by linarith only
        [mul_le_mul_of_nonneg_left (log_moment x hx h hy yu avg) hp])

end
end Spanning.Review87.Centers
