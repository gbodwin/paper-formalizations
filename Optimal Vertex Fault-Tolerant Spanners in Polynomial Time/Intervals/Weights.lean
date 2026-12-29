import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace PolynomialVFT.Interval
open Finset Real
open ArithmeticFunction hiding log

def P (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Λ d
def F (n : ℕ) : ℝ := log (Nat.factorial n)

theorem mono {n m : ℕ} (h : n ≤ m) : P n ≤ P m :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) fun _ _ _ => vonMangoldt_nonneg

theorem expanded {n m : ℕ} (h : n ≤ m) :
    F n = ∑ d ∈ Ioc 0 m, ((n/d : ℕ) : ℝ) * Λ d := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have hd : ((Ioc 0 m).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun e => ⟨e.2,by omega⟩,fun e =>
        ⟨⟨Nat.pos_of_dvd_of_pos e.1 (by omega),(Nat.le_of_dvd (by omega) e.1).trans h⟩,e.1⟩⟩
    have he : F (n+1) = F n + log ((n+1 : ℕ) : ℝ) := by
      simp only [F,Nat.factorial_succ,Nat.cast_mul]
      rw [log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]
    rw [he,ih (by omega),← vonMangoldt_sum,← hd,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [Nat.succ_div]
    split <;> simp [add_mul]

def lower (f : ℕ → ℝ) := f 1 + f 30 - f 2 - f 3 - f 5

def upper (f : ℕ → ℝ) := f 1 + f 10 + f 14 + f 21 + f 30
   - f 2 - f 3 - f 5 - f 7 - f 20 - f 42 - f 420

def lo (m : ℕ) := lower (fun i => F (m/i))
def hi (m : ℕ) := upper (fun i => F (m/i))

theorem lo_nat (m : ℕ) : m/1 + m/30 ≤ 1 + m/2 + m/3 + m/5 := by
  have finite : ∀ x : Fin 30, x.val/1 + x.val/30 ≤ 1 + x.val/2 + x.val/3 + x.val/5 := by decide
  let x := m%30
  let y := m/30
  have h : x/1 + x/30 ≤ 1 + x/2 + x/3 + x/5 := finite ⟨x,Nat.mod_lt _ (by decide)⟩
  have hxy : m = x + 30*y := (Nat.mod_add_div m 30).symm
  have h1 : m/1 = x/1 + 30*y := by
    conv => lhs; rw [hxy,show 30*y = 1*(30*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h30 : m/30 = x/30 + 1*y := by
    conv => lhs; rw [hxy,show 30*y = 30*(1*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h2 : m/2 = x/2 + 15*y := by
    conv => lhs; rw [hxy,show 30*y = 2*(15*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h3 : m/3 = x/3 + 10*y := by
    conv => lhs; rw [hxy,show 30*y = 3*(10*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h5 : m/5 = x/5 + 6*y := by
    conv => lhs; rw [hxy,show 30*y = 5*(6*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  rw [h1, h30, h2, h3, h5]
  omega

theorem lo_step (m : ℕ) : lower (fun i => ((m/i : ℕ) : ℝ)) ≤ 1 := by
  unfold lower
  have h : ((m/1 : ℕ) : ℝ) + ((m/30 : ℕ) : ℝ) ≤ 1 + ((m/2 : ℕ) : ℝ) + ((m/3 : ℕ) : ℝ) + ((m/5 : ℕ) : ℝ) := by exact_mod_cast lo_nat m
  linarith only [h]

set_option maxRecDepth 4096 in
theorem hi_nat (m : ℕ) : m/2 + m/3 + m/5 + m/7 + m/20 + m/42 + m/420 ≤ m/1 + m/10 + m/14 + m/21 + m/30 := by
  have finite : ∀ x : Fin 420, x.val/2 + x.val/3 + x.val/5 + x.val/7 + x.val/20 + x.val/42 + x.val/420 ≤ x.val/1 + x.val/10 + x.val/14 + x.val/21 + x.val/30 := by decide
  let x := m%420
  let y := m/420
  have h : x/2 + x/3 + x/5 + x/7 + x/20 + x/42 + x/420 ≤ x/1 + x/10 + x/14 + x/21 + x/30 := finite ⟨x,Nat.mod_lt _ (by decide)⟩
  have hxy : m = x + 420*y := (Nat.mod_add_div m 420).symm
  have h1 : m/1 = x/1 + 420*y := by
    conv => lhs; rw [hxy,show 420*y = 1*(420*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h10 : m/10 = x/10 + 42*y := by
    conv => lhs; rw [hxy,show 420*y = 10*(42*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h14 : m/14 = x/14 + 30*y := by
    conv => lhs; rw [hxy,show 420*y = 14*(30*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h21 : m/21 = x/21 + 20*y := by
    conv => lhs; rw [hxy,show 420*y = 21*(20*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h30 : m/30 = x/30 + 14*y := by
    conv => lhs; rw [hxy,show 420*y = 30*(14*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h2 : m/2 = x/2 + 210*y := by
    conv => lhs; rw [hxy,show 420*y = 2*(210*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h3 : m/3 = x/3 + 140*y := by
    conv => lhs; rw [hxy,show 420*y = 3*(140*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h5 : m/5 = x/5 + 84*y := by
    conv => lhs; rw [hxy,show 420*y = 5*(84*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h7 : m/7 = x/7 + 60*y := by
    conv => lhs; rw [hxy,show 420*y = 7*(60*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h20 : m/20 = x/20 + 21*y := by
    conv => lhs; rw [hxy,show 420*y = 20*(21*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h42 : m/42 = x/42 + 10*y := by
    conv => lhs; rw [hxy,show 420*y = 42*(10*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  have h420 : m/420 = x/420 + 1*y := by
    conv => lhs; rw [hxy,show 420*y = 420*(1*y) by ring,Nat.add_mul_div_left _ _ (by decide)]
  rw [h1, h10, h14, h21, h30, h2, h3, h5, h7, h20, h42, h420]
  omega

theorem hi_step (m : ℕ) : 0 ≤ upper (fun i => ((m/i : ℕ) : ℝ)) := by
  unfold upper
  have h : ((m/2 : ℕ) : ℝ) + ((m/3 : ℕ) : ℝ) + ((m/5 : ℕ) : ℝ) + ((m/7 : ℕ) : ℝ) + ((m/20 : ℕ) : ℝ) + ((m/42 : ℕ) : ℝ) + ((m/420 : ℕ) : ℝ) ≤ ((m/1 : ℕ) : ℝ) + ((m/10 : ℕ) : ℝ) + ((m/14 : ℕ) : ℝ) + ((m/21 : ℕ) : ℝ) + ((m/30 : ℕ) : ℝ) := by exact_mod_cast hi_nat m
  linarith only [h]

end PolynomialVFT.Interval
