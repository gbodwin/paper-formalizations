prelude
import Deletion56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

def depth (u : Nat) := 4*(u^2)
def root (N k : Nat) := 2^(L N/k)
def growth (N k : Nat) := 4*root N k
def weightFee (N k T : Nat) := 8192*T*L N*(k*k)*((k+1)*(k+1))
def reserve (N : Nat) := weightFee N (depth (L N)) (3*L N)
def loss (N D : Nat) :=
  reserve N + denom (2*reserve N) (4*L N) (depth (L N)) (D*L N) (3*L N)

theorem reserve_pos (N : Nat) : 0<reserve N := by
  have l : 0<L N := Nat.succ_pos _
  have k : 0<depth (L N) := Nat.mul_pos (by decide) (Nat.pow_pos l)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) l)) l) (Nat.mul_pos k k))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem goodLoss (N D : Nat) : 0<loss N D := Nat.lt_of_lt_of_le (reserve_pos N) (Nat.le_add_right _ _)
theorem depth_pos (pu : 0<u) : 0<depth u := Nat.mul_pos (by decide) (Nat.pow_pos pu)
theorem growth_ok (N k : Nat) : 4≤growth N k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem root_ok (pk : 0<k) : N≤(growth N k)^k := by
  apply Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=N)))
  change 2^L N ≤ (2^2 * 2^(L N/k))^k
  rw [←Nat.pow_add,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mod_lt (L N) pk
  have eq := Nat.mod_add_div (L N) k
  rw [Nat.add_mul,Nat.mul_comm (L N/k)]
  omega

theorem root_cap (hn : 0<N) : (root N (depth u)^3)^(u^2) ≤ N := by
  unfold root
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply (Nat.le_log2 (Nat.ne_of_gt hn)).mp
  have l := Nat.div_mul_le_self (L N) (depth u)
  rw [depth,←Nat.mul_assoc,Nat.mul_right_comm] at l
  rw [depth,←Nat.mul_assoc,Nat.mul_right_comm]
  unfold L at *
  omega

theorem slack (pu : 2≤u) : 2*(2*(3*u)*length (depth u) h) ≤ (u^20)*h := by
  have val : length (depth u) h = 128*u^4*h := by
    unfold length Host.span radius depth
    rw [←Nat.two_mul,show 128=2*4*4*4 by decide,show 4=2+2 by decide,Nat.pow_add]
    ac_rfl
  rw [val]
  have a : 1536 ≤ u^15 := Nat.le_trans (by decide) (Nat.pow_le_pow_left pu 15)
  calc
    _ = 1536*u^5*h := by
      rw [show 1536=2*2*3*128 by decide,Nat.pow_succ u 4];ac_rfl
    _ ≤ u^15*u^5*h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)
    _ = _ := by rw [←Nat.pow_add]
end Pure56
