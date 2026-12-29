import TrimBand
import Density
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

theorem test_sum (A : Mat (V k)) :
    ∑ i, form A (bit i) = ∑ p : V k × V k, A p * dot p.1 p.2 := by
  simp only [form,bil,dot,mul_sum,mul_assoc]
  rw [sum_comm]

theorem band_lower {B : Mat (V k)} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : (k:ℝ)*t^2 = 4) (hn : ∀ p, 0 ≤ B p)
    (hc : Close (band k t) B (5*(t*total (band k t)/1000))) :
    4*total (band k t)/5 ≤ trace B*t^2 := by
  let A := band k t
  have ha : 0 ≤ total A := sum_nonneg fun p _ => (bandGraph k t).nonneg p
  have htB : total B ≤ total A + 5*(t*total A/1000) := by
    let C : Cut (V k) := (fun _ => true,fun _ => true)
    have h : -(5*(t*total A/1000)) ≤ rect (A-B) C := (abs_le.mp (hc C)).1
    rw [rect_sub,show rect A C = total A by simp [C,inside,rect,total],
      show rect B C = total B by simp [C,inside,rect,total]] at h
    linarith only [h]
  have hA : 3 * total A ≤ t * ∑ p : V k × V k, A p * dot p.1 p.2 := by
    rw [total,mul_sum,mul_sum]
    apply sum_le_sum
    intro p _
    unfold A band
    split
    next h => simpa using h.1
    simp
  have hb (i : Fin k) : form A (bit i) - form B (bit i) ≤ 4*(5*(t*total A/1000))*1^2 :=
    (abs_le.mp (transfer hc (bit i) zero_lt_one
      (by intro x; unfold bit sgn; split <;> norm_num))).2
  have hsum := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,test_sum,test_sum] at hsum
  have htrace : 2*t*(∑ p : V k × V k, B p * dot p.1 p.2) - 5*total B ≤ trace B*t^2 := by
    rw [total,trace,mul_sum,mul_sum,← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro p _
    have h : 2*t*dot p.1 p.2 - 5 ≤ (dot p.1 p.2 ^ 2 - k)*t^2 := by
      linarith only [he,sq_nonneg (t * dot p.1 p.2 - 1)]
    linarith only [mul_le_mul_of_nonneg_left h (hn p)]
  change 4*total A/5 ≤ _
  apply le_trans _ htrace
  linarith only [ha,htB,hA,mul_le_mul_of_nonneg_left hsum ht,
    congrArg (fun v : ℝ => v*total A) he,mul_le_mul_of_nonneg_right ht' ha]

end GraphRegularity.Cube
