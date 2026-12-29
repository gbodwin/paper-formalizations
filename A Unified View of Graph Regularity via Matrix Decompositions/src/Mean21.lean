import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V]

def E (f : V → ℝ) := (∑ x, f x) / Fintype.card V
theorem Ec [Nonempty V] (a : ℝ) : E (fun _ : V => a) = a := by
  have h : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [E,mul_div_cancel_left₀ _ h]
theorem Ea (f g : V → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp [E,sum_add_distrib,add_div]
theorem Es (f g : V → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp [E,sum_sub_distrib,sub_div]
theorem Em (a : ℝ) (f : V → ℝ) : E (fun x => a * f x) = a * E f := by
  simp [E,← mul_sum,mul_div_assoc]
theorem Er (f : V → ℝ) (a : ℝ) : E (fun x => f x * a) = E f * a := by
  simp [E,← sum_mul,div_mul_eq_mul_div]
theorem Et (s : Finset I) (f : I → V → ℝ) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  unfold E
  rw [sum_comm,sum_div]
theorem Enn {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

def dot (f g : V → ℝ) := E fun x => f x * g x
def Test (f : V → ℝ) := (∀ x, 0 ≤ f x) ∧ dot f f ≤ 1
def band (u : V → ℝ) (a : ℝ) := fun x => (1 + a * u x)/2
def Sign (a : ℝ) := a = 1 ∨ a = -1

structure Family (I V : Type) [Fintype V] where
  u : I → V → ℝ
  sign : ∀ i x, Sign (u i x)
  flip : V ≃ V
  odd : ∀ i x, u i (flip x) = -u i x
  orth : ∀ i j, dot (u i) (u j) = if i = j then 1 else 0

variable (U : Family I V)
theorem zeroMean (i : I) : E (U.u i) = 0 := by
  have h := Equiv.sum_comp U.flip (U.u i)
  simp_rw [U.odd,sum_neg_distrib] at h
  simp [E,show ∑ x, U.u i x = 0 by linarith only [h]]

theorem band_bit (i : I) {a : ℝ} (ha : Sign a) (x : V) :
    band (U.u i) a x = 0 ∨ band (U.u i) a x = 1 := by
  rcases ha with rfl|rfl <;> rcases U.sign i x with h|h <;> norm_num [band,h]

theorem band_mean [Nonempty V] (i : I) (a : ℝ) : E (band (U.u i) a) = 1/2 := by
  unfold band
  simp only [div_eq_mul_inv,Er,Ea,Em,Ec,zeroMean]
  ring
theorem band_dot (i j : I) (a : ℝ) :
    dot (U.u i) (band (U.u j) a) = if i = j then a/2 else 0 := by
  have h (x) : U.u i x * band (U.u j) a x = (U.u i x + a * (U.u i x * U.u j x)) * (2:ℝ)⁻¹ := by
    unfold band
    ring
  unfold dot
  simp_rw [h,Er,Ea,Em,zeroMean]
  change (0 + a * dot (U.u i) (U.u j)) * (2:ℝ)⁻¹ = _
  rw [U.orth]
  split <;> ring

variable [Fintype I]
def push (a : I → ℝ) (x : V) := ∑ i, a i * U.u i x
theorem pair (a : I → ℝ) (f : V → ℝ) :
    dot (push U a) f = ∑ i, a i * dot (U.u i) f := by
  simp only [push,dot,sum_mul,mul_assoc]
  unfold E
  rw [sum_comm,sum_div]
  simp_rw [← mul_sum,mul_div_assoc]

theorem pnorm (a : I → ℝ) :
    dot (push U a) (push U a) = ∑ i, a i ^ 2 := by
  rw [pair]
  apply sum_congr rfl
  intro i _
  have sym : dot (U.u i) (push U a) = dot (push U a) (U.u i) := by simp [dot,mul_comm]
  simp [sym,pair,U.orth,sq]
def power (f : V → ℝ) := ∑ i, dot (U.u i) f ^ 2

theorem bessel [Nonempty V] {f : V → ℝ} (hf : Test f) : (E f)^2 + power U f ≤ 1 := by
  let a (i : I) := dot (U.u i) f
  let p := push U a
  have z : E p = 0 := by
    change E (fun x => ∑ i, a i * U.u i x) = 0
    rw [Et (f:=fun i x => a i * U.u i x)]
    simp [Em,zeroMean]
  have c : E (fun x => p x * f x) = power U f := by
    change dot (push U a) _ = _
    simp only [pair,power,a,sq]
  have d : E (fun x => p x * p x) = power U f := pnorm U a
  have h := Enn (f:=fun x => f x * f x + p x * p x + (E f)^2 -
    (2 * (p x*f x) + (2*E f)*f x - (2*E f)*p x))
    (fun x => by linarith only [sq_nonneg (f x - p x - E f)])
  rw [Es,Ea,Ea,Ec,Es,Ea,Em,Em,Em,z,c,d] at h
  have h1 : E (fun x => f x*f x) ≤ 1 := hf.2
  linarith only [h,h1]

theorem half {f : V → ℝ} (hf : Test f) : power U f ≤ 1/2 := by
  let a (i : I) := dot (U.u i) f
  let p := push U a
  have c : E (fun x => p x * f x) = power U f := by
    change dot (push U a) _ = _
    simp only [pair,power,a,sq]
  have d : E (fun x => p x * p x) = power U f := pnorm U a
  have odd (x) : p (U.flip x) = -p x := by simp [p,push,U.odd]
  have flip (g : V → ℝ) : E (fun x => g (U.flip x)) = E g := by unfold E; rw [Equiv.sum_comp]
  have cd : E (fun x => p x * f (U.flip x)) = - power U f := by
    rw [← c,← flip (fun x => p x * f x)]
    simp [odd,E,neg_div]
  have h := Enn (f:=fun x => f x*f x + f (U.flip x)*f (U.flip x) + 4*(p x*p x) -
    (4*(p x*f x)-4*(p x*f (U.flip x))))
    (fun x => by
      linarith only [sq_nonneg (f x - f (U.flip x) - 2*p x),
        mul_nonneg (hf.1 x) (hf.1 (U.flip x))])
  rw [Es,Ea,Ea,Em,Es,Em,Em,c,cd,d,flip (fun x => f x*f x)] at h
  have h1 : E (fun x => f x*f x) ≤ 1 := hf.2
  linarith only [h,h1]

end Greedy
