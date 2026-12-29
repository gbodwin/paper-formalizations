import LightEFTSpanners.CorrectedBudgetSearch

/-! Convert the rational weights to integers using the product of
the input denominators. Preserve all comparisons with two times an
arbitrary competing edge set. -/
namespace LightEFTSpanners.SeedBudget
open Finset Raw Raw.Binary
variable {n : ℕ} {xs : List (Row n)}

def scale (xs : List (Row n)) := (xs.map fun r => r.weight.den).prod

def integer (xs : List (Row n)) (e : Key n) :=
  let w := weight xs e
  w.num.toNat * (scale xs / w.den)

theorem scale_pos (xs : List (Row n)) : 0 < scale xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons r xs ih => exact Nat.mul_pos r.weight.den_pos ih

theorem divides (xs : List (Row n)) (e : Key n) : (weight xs e).den ∣ scale xs := by
  induction xs with
  | nil => simp [weight,scale]
  | cons r xs ih =>
    rw [weight_cons]
    change _ ∣ r.weight.den * scale xs
    split
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right ih _

theorem integer_eq (hv : Valid xs) (e : Key n) :
    (integer xs e:ℚ) = scale xs * weight xs e := by
  let w := weight xs e
  have hn : (w.num.toNat:ℚ) = (w.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (weight_nonneg hv e))
  have he : (w.num:ℚ) = w * w.den :=
    (div_eq_iff (by exact_mod_cast w.den_ne_zero : (w.den:ℚ) ≠ 0)).mp w.num_div_den
  have hd : (w.den:ℚ) * ((scale xs / w.den : ℕ):ℚ) = scale xs := by
    exact_mod_cast Nat.mul_div_cancel' (divides xs e)
  change ((w.num.toNat * (scale xs / w.den) : ℕ):ℚ) = _ * w
  rw [Nat.cast_mul,hn,he,mul_assoc,hd,mul_comm]

theorem paid_eq_real (hv : Valid xs) (F : Finset (Key n)) :
    (paid (integer xs) F:ℝ) = (scale xs:ℝ) * ∑ e ∈ F, realWeight xs e := by
  rw [paid,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  have he := congrArg (fun y : ℚ => (y:ℝ)) (integer_eq hv e)
  simpa [realWeight] using he

theorem compare_real (hv : Valid xs) {F R : Finset (Key n)}
    (h : paid (integer xs) F ≤ 2*paid (integer xs) R) :
    ∑ e ∈ F, realWeight xs e ≤ 2*∑ e ∈ R, realWeight xs e := by
  have hp : (0:ℝ) < scale xs := by exact_mod_cast scale_pos xs
  apply le_of_mul_le_mul_left _ hp
  have hh : (paid (integer xs) F:ℝ) ≤ 2*(paid (integer xs) R:ℝ) := by exact_mod_cast h
  rw [paid_eq_real hv,paid_eq_real hv,mul_left_comm (2:ℝ)] at hh
  exact hh

theorem scale_bound {b : ℕ} (h : Encoded xs b) : scale xs ≤ 2^(b*xs.length) := by
  induction xs with
  | nil => simp [scale]
  | cons r xs ih =>
    have ht : Encoded xs b := ⟨h.1,fun v hv => h.2 v (List.mem_cons_of_mem _ hv)⟩
    have hr := (h.2 r List.mem_cons_self).2.2
    rw [List.length_cons,Nat.mul_succ,pow_add,mul_comm]
    exact Nat.mul_le_mul hr.le (ih ht)

end LightEFTSpanners.SeedBudget
