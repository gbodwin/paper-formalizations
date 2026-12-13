import OnlineReachabilityPreservers.RowBandCleaning
import OnlineReachabilityPreservers.HalfSixSqrt

/-! At six the loss for a cap measured in multiples of the mean
depends on the square root of a logarithm of that multiple. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset RowBand
variable {n p M B C : ℕ}

def rootLoss (B : ℕ) :=
  768000*((16000*(Nat.sqrt (Nat.log 2 (2*B)) + 1))*(4*32100))

theorem ratio (K q B : ℕ) : B*K/q/(K/q) ≤ 2*B := by
  by_cases zero : K/q = 0
  · simp [zero]
  have pos : 0 < q := by by_contra! neg; simp [Nat.eq_zero_of_le_zero neg] at zero
  have fit : K ≤ q*(2*(K/q)) :=
    (Nat.lt_mul_div_succ K pos).le.trans (Nat.mul_le_mul_left _ (by omega))
  have bound : B*K/q ≤ 2*B*(K/q) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    exact (Nat.mul_div_le _ _).trans ((Nat.mul_le_mul_left B fit).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero zero)
  exact (Nat.div_mul_le_self _ _).trans bound

theorem sqrt_clean (short : Short n p 6 M C B) (positive : 0 < M) :
    Clean n p 6 M (C*rootLoss B) := by
  obtain ⟨v,hv,q,hq,rows,ss,ok,share,cap,small⟩ := short
  let K := ∑ j, (rows j).length
  have good : 0 < K := Nat.pos_of_mul_pos_left (positive.trans_le share)
  have len (i) : (rows i).length ≤ B*K/q := by
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr
    rw [mul_comm]
    exact small i
  obtain ⟨u,hu,w,hw,out,nd,free,keep,under,caps⟩ :=
    regularization_list_output_average_half_six_sqrt_log_capped rows ss ok good len
  have cost : halfSixSqrtLoss (B*K/q) q K ≤ rootLoss B := by
    have bound := Nat.sqrt_le_sqrt (Nat.log_mono_right (b:=2) (ratio K q B))
    unfold halfSixSqrtLoss rootLoss
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ bound)))
  refine ⟨u,hu.trans hv,w,hw.trans hq,out,nd,free,?_,under.trans cap,caps⟩
  rw [mul_assoc]
  exact share.trans (Nat.mul_le_mul_left _ (keep.trans (Nat.mul_le_mul_right _ cost)))

end OnlineReachabilityPreservers.Tail
