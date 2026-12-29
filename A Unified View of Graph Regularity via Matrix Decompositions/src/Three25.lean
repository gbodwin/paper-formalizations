import Printed16
noncomputable section
open Finset
namespace GraphRegularity.Three25
open Appendix ScanFailure

def M : Mat I := fun p => if p.1 = p.2 then -10 else 1
def y : Mat I := fun p => if p.1 = p.2 then 0 else 1/3
def f : I → ℝ := fun _ => 1/3

theorem feasible : Printed 2 2 f f y := by
  have h : Guess 2 := .inr (.inl rfl)
  apply (scaled h h).mpr
  rw [Real.sqrt_mul_self (by norm_num)]
  have e : scale 2 y = frac := by
    funext p
    unfold scale y frac
    split <;> norm_num
  rw [e,show scale 2 f = fun _ => 2/3 by funext i; norm_num [f,scale]]
  exact feasible_bad

def gain (l : ℝ) (z : Mat I) := ∑ p, (M p+l)*z p

theorem value (l : ℝ) : gain l y = 2 + 2*l := by
  norm_num [gain,M,y,Fintype.sum_prod_type,Fin.sum_univ_succ,I]
  ring

theorem optimal (l : ℝ) {s t z} (hz : Printed 2 2 s t z) :
    gain l z ≤ gain l y := by
  have hx := hz.2.2.2.2.2
  rw [Real.sqrt_mul_self (by norm_num)] at hx
  have h : gain l z ≤ ∑ p, (1+l)*z p := by
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (hz.2.2.1 p).1
    unfold M
    split <;> linarith
  rw [← mul_sum,hx] at h
  rw [value]
  linarith

def num (C : Cut I) : ℤ :=
  ∑ p : I × I, if inside C p then (if p.1 = p.2 then -10 else 1) else 0

theorem enumeration : ∀ C : Cut I, num C ≤ 0 ∨ num C^2 ≤ 2*(count C.1 * count C.2) := by
  decide +kernel

theorem gap (l : ℝ) (C : Cut I) (hp : 0 < vol unitD C.1 * vol unitD C.2) :
    rect M C / Real.sqrt (vol unitD C.1 * vol unitD C.2) + 2*l < gain l y := by
  have hc (S : I → Bool) : vol unitD S = (count S : ℝ) := by simp [vol,unitD,count]
  have he : rect M C = (num C : ℝ) := by simp [rect,M,num]
  rw [value,add_lt_add_iff_right,div_lt_iff₀ (Real.sqrt_pos.mpr hp)]
  rcases enumeration C with h|h
  · rw [he]
    exact lt_of_le_of_lt (by exact_mod_cast h : (num C:ℝ) ≤ 0) (by positivity)
  have hx : rect M C ^ 2 ≤ 2*(vol unitD C.1 * vol unitD C.2) := by
    rw [he,hc,hc]
    exact_mod_cast h
  apply lt_of_le_of_lt (le_abs_self _)
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp.le]
  linarith

end GraphRegularity.Three25
