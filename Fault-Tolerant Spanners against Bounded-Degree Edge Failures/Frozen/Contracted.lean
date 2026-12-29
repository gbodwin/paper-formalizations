prelude
import RowAction
namespace TraceBound
open LocalGraph WalkMix
variable {n B b d D H q : Nat} {f : State n}

theorem row_bound (r : Regular f d D) (s : Scale f B) (u : V n → Nat) :
    (b*b*d : Int)*norm f (image f B u) ≤
    (B*B : Int)*dot (mv (centered b f) (zeroMean (dev f u)))
      (mv (centered b f) (zeroMean (dev f u))) := by
  rw [norm,dot,← TraceBound.left,← TraceBound.left]
  apply monoZ
  intro x _
  let z := image f B u x
  let w := mv (centered b f) (zeroMean (dev f u)) x
  have hn := Int.mul_nonneg (square (b : Int)) (Int.mul_nonneg
    (Int.natCast_nonneg (deg f x)) (square z))
  have hh := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (r.low x)) hn
  have he : (B : Int)*w = (b : Int)*deg f x*z := transform s u x
  apply Int.le_trans _ (Int.le_trans hh _)
  · exact Int.le_of_eq (by unfold z;ac_rfl)
  · change _ ≤ (B*B : Int)*(w*w)
    rw [show (B*B : Int)*(w*w) = (B*w)*(B*w) by ac_rfl,he]
    exact Int.le_of_eq (by ac_rfl)

theorem energy_bound (hn : 0 < n) (r : Regular f d D) (s : Scale f B)
    (h : Bound (centered b f) H) (u : V n → Nat) :
    b*b*d*d*energy f (act f B u) ≤ B*B*H*energy f u := by
  let a := dev f u
  have h₁ : (n*n : Int)*(energy f (act f B u) : Int) ≤ norm f (image f B u) := by
    rw [dev_norm]; exact recenter _ _ _
  have h₂ : (d : Int)*dot (zeroMean a) (zeroMean a) ≤ (n*n : Int)*(energy f u : Int) := by
    rw [dev_norm]
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (project a) (Int.natCast_nonneg d))
    rw [Int.mul_left_comm]
    exact Int.mul_le_mul_of_nonneg_left (low r a) (square _)
  have h₃ := Int.le_trans (Int.le_trans (Int.mul_le_mul_of_nonneg_left h₁
    (Int.mul_nonneg (square (b : Int)) (Int.natCast_nonneg d))) (row_bound (b:=b) r s u))
    (Int.mul_le_mul_of_nonneg_left (h (zeroMean a)) (square _))
  rw [← Int.ofNat_le]
  apply Int.le_of_mul_le_mul_left _ (show (0 : Int) < ↑(n*n) from by
    have := Nat.mul_pos hn hn; omega)
  simp only [Int.natCast_mul] at h₃ ⊢
  apply Int.le_trans _ (Int.le_trans (Int.mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg d)) _)
  · exact Int.le_of_eq (by ac_rfl)
  apply Int.le_trans _ (Int.le_trans (Int.mul_le_mul_of_nonneg_left h₂
    (Int.mul_nonneg (square (B : Int)) (Int.natCast_nonneg H))) _)
  · exact Int.le_of_eq (by ac_rfl)
  · exact Int.le_of_eq (by ac_rfl)

theorem contracts (hn : 0 < n) (r : Regular f d D) (s : Scale f B)
    (h : Bound (centered b f) H) (hp : 0 < H) (hq : q*q*H ≤ b*b*d*d) :
    Contracts f B q := by
  intro u
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_right_comm,Nat.mul_right_comm (B*B)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hq) (energy_bound hn r s h u)
end TraceBound
