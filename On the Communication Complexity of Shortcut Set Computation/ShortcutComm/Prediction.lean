import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-! Information bound for the randomized DISJ dependency. A leaf
label of r bits has at most r nats of entropy. We use the variational
form of this inequality with product weights on independent fair bits. -/

namespace ShortcutComm.Info
noncomputable section
open Finset

abbrev Cube (I : Type) := I → Bool
abbrev Label (r : ℕ) := Fin r → Bool

def sign : Bool → ℝ
  | false => 1
  | true => -1

def agree (a b : Bool) : ℝ := sign a * sign b

def weight (θ : ℝ) (a b : Bool) : ℝ := 1 + θ * agree a b

variable {θ : ℝ} {I : Type} {r : ℕ}

theorem weight_pos (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (a b : Bool) : 0 < weight θ a b := by
  cases a <;> cases b <;> simp [weight,agree,sign] <;> linarith

theorem log_low {u : ℝ} (hu : -(1/2) ≤ u) : u - 2*u^2 ≤ Real.log (1+u) := by
  have hp : 0 < 1+u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have ht : (1+u)⁻¹ ≤ 1 - u + 2*u^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 2*u+1 by linarith)]
  linarith

theorem weight_log (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (a b : Bool) :
    θ * agree a b - 2 * θ^2 ≤ Real.log (weight θ a b) := by
  have hu : -(1/2) ≤ θ * agree a b := by
    cases a <;> cases b <;> simp [agree,sign] <;> linarith
  have he : (θ * agree a b)^2 = θ^2 := by
    cases a <;> cases b <;> simp [agree,sign]
  simpa only [weight,he] using log_low hu

theorem weight_total (θ : ℝ) (a : Bool) : ∑ b, weight θ a b = 2 := by
  rw [Fintype.sum_bool]
  cases a <;> simp [weight,agree,sign] <;> ring

variable [Fintype I] [DecidableEq I]

def volume (I : Type) [Fintype I] [DecidableEq I] : ℝ := Fintype.card (Cube I)

theorem volume_eq (I : Type) [Fintype I] [DecidableEq I] :
    volume I = 2 ^ Fintype.card I := by simp [volume,Cube]

theorem volume_pos (I : Type) [Fintype I] [DecidableEq I] : 0 < volume I := by
  rw [volume_eq]; positivity

def product (θ : ℝ) (a w : Cube I) := ∏ i, weight θ (a i) (w i)

theorem product_total (θ : ℝ) (a : Cube I) : ∑ w, product θ a w = volume I := by
  unfold product
  rw [← Fintype.prod_sum (fun i b => weight θ (a i) b)]
  simp only [weight_total,prod_const,card_univ,volume_eq]

omit [DecidableEq I] in
theorem product_pos (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (a w : Cube I) :
    0 < product θ a w := Finset.prod_pos fun _ _ => weight_pos h0 h1 _ _

omit [DecidableEq I] in
theorem product_log (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (a w : Cube I) :
    θ * (∑ i, agree (a i) (w i)) - Fintype.card I * (2 * θ^2) ≤
      Real.log (product θ a w) := by
  unfold product
  rw [Real.log_prod (fun _ _ => (weight_pos h0 h1 _ _).ne')]
  have h := Finset.sum_le_sum (s := univ) (fun i _ => weight_log h0 h1 (a i) (w i))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  exact h

theorem log_upper {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (hc : ∑ x, p x ≤ 2^r * Fintype.card X) :
    ∑ x, Real.log (p x) ≤ (Fintype.card X : ℝ) * r := by
  have ht : 0 < (2:ℝ)^r := by positivity
  have hb : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : Real.log ((2:ℝ)^r) ≤ r := by
    rw [Real.log_pow]; exact mul_le_of_le_one_right (by positivity) hb
  have h x : Real.log (p x) ≤ p x * ((2:ℝ)^r)⁻¹ - 1 + r := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hp x) ht)
    rw [Real.log_div (hp x).ne' ht.ne',div_eq_mul_inv] at h
    linarith
  have he := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at he
  have he' : (∑ x, p x) * ((2:ℝ)^r)⁻¹ ≤ Fintype.card X := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht,mul_comm (Fintype.card X : ℝ)]
    exact hc
  linarith

theorem prediction (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (f : Cube I → Label r) (a : Label r → Cube I) :
    θ * (∑ w, ∑ i, agree (a (f w) i) (w i)) ≤
      volume I * (r + Fintype.card I * (2*θ^2)) := by
  have hc : ∑ w, product θ (a (f w)) w ≤ 2^r * Fintype.card (Cube I) := by
    calc
      _ ≤ ∑ w, ∑ t, product θ (a t) w :=
        sum_le_sum fun w _ => single_le_sum
          (f := fun t => product θ (a t) w)
          (fun _ _ => (product_pos h0 h1 _ _).le) (mem_univ (f w))
      _ = _ := by
        rw [sum_comm]
        simp [product_total,Label,volume]
  have hu := log_upper _ (fun _ => product_pos h0 h1 _ _) hc
  have hl := Finset.sum_le_sum (s := univ)
    (fun w _ => product_log h0 h1 (a (f w)) w)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hl
  unfold volume
  linarith

end
end ShortcutComm.Info
