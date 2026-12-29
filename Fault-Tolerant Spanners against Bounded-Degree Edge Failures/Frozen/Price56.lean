prelude
import Numbers56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

def index (N W : Nat) := (W/reserve N).log2
def breadth (N W : Nat) := 2^(index N W+1)
def bill (N k T h b : Nat) :=
  Host.allowance N (radius k h) k (growth N k)
    (demand (growth N k*L N) b T)

theorem exactPrice :
    bill N k T h b = h*N*(4096*T*L N*(k*k)*((k+1)*(k+1))*b)*root N k^3 := by
  unfold bill Host.allowance Host.tax Host.rate Host.span radius demand growth
  rw [←Nat.two_mul,←Nat.two_mul,show 4096=2*2*4*4*4*2*2*4 by decide]
  rw [Nat.pow_succ _ 2,Nat.pow_two]
  ac_rfl

theorem upperFee (ul : u≤L N) :
    weightFee N (depth u) (3*u) ≤ reserve N := by
  have d := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ul 2)
  have e := Nat.succ_le_succ d
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ul))) (Nat.mul_le_mul d d)) (Nat.mul_le_mul e e)

theorem upperLoss (ul : u≤L N) :
    denom (2*reserve N) (4*L N) (depth u) (D*u) (3*u) ≤ loss N D := by
  have d := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ul 2)
  have r := Nat.mul_le_mul (Nat.mul_le_mul_left 4 d) (Nat.mul_le_mul_left D ul)
  have l := Nat.mul_le_mul d r
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.add_le_add l l)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ul)))))
    (Nat.le_add_left _ _)

theorem grid_low : W ≤ 2*reserve N*2^(index N W) := by
  have a : W/reserve N < breadth N W := Nat.lt_log2_self
  have b := (Nat.div_lt_iff_lt_mul (reserve_pos N)).mp a
  unfold breadth at b
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm] at b
  exact Nat.le_of_lt b

theorem grid_high (ok : reserve N ≤ W) :
    reserve N * breadth N W ≤ 2*W := by
  have d : 0 < W/reserve N := Nat.div_pos ok (reserve_pos N)
  have a : 2^(index N W) ≤ W/reserve N := (Nat.le_log2 (Nat.ne_of_gt d)).mp (Nat.le_refl _)
  have b := (Nat.le_div_iff_mul_le (reserve_pos N)).mp a
  unfold breadth
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (reserve N),Nat.mul_comm 2 W]
  exact Nat.mul_le_mul_right _ b

theorem boundPrice (ok : reserve N ≤ W) (ul : u≤L N) :
    bill N (depth u) (3*u) h (breadth N W) ≤ h*N*W*root N (depth u)^3 := by
  rw [exactPrice]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  have e := Nat.le_trans (Nat.mul_le_mul_right _ (upperFee ul)) (grid_high ok)
  unfold weightFee at e
  simp only [←Nat.mul_assoc] at e ⊢
  exact e
end Pure56
