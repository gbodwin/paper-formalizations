prelude
import Price56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

theorem summary (pk : 0<k) :
    N*demand (growth N k*L N) b T ≤ bill N k T 1 b := by
  have pm := growth_ok N k
  have a : 0<Host.span (radius k 1) k :=
    Nat.lt_of_lt_of_le (Nat.mul_pos pk (Nat.mul_pos (Nat.mul_pos (by decide) pk) (by decide)))
      (Nat.le_add_right _ _)
  have g : 0<growth N k := by omega
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right N (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) g) g))
      (Nat.le_mul_of_pos_right _ a))

theorem fast (hn : 0<N) (pu : 0<u) (ok : reserve N ≤ W) (ul : u≤L N) (top : W≤N*N) :
    N*rate N (growth N (depth u)) (index N W) (3*u) < 2^(4*L N) := by
  have m := Nat.le_trans (summary (depth_pos pu)) (boundPrice (h:=1) ok ul)
  rw [Nat.one_mul] at m
  have j : root N (depth u)^3 ≤ N := Nat.le_trans
    (Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos pu)) _) (root_cap hn)
  apply Nat.lt_of_le_of_lt (Nat.le_trans m (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) j))
  rw [Nat.mul_comm 4,Nat.pow_mul,← Nat.pow_two,Nat.mul_comm N (N^2),← Nat.pow_succ,← Nat.pow_succ]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)

def tune (hn : 0<N) (pu : 2≤u) (pd : 0<D) (ul : u≤L N)
    (ok : reserve N ≤ W) (top : W≤N*N)
    (hops : N≤(Event38.floorLoad W (loss N D))^(3*u)) :
    Tune N W (D*u) (u^20) (loss N D) := by
  have up : 0<u := by omega
  have pk := depth_pos up
  have pb := goodLoss N D
  have low : W ≤ loss N D * breadth N W := by
    have a := Nat.le_trans (grid_low (N:=N) (W:=W))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right (reserve N)
        (denom (2*reserve N) (4*L N) (depth (L N)) (D*L N) (3*L N)))))
    unfold breadth loss
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_left_comm]
    rw [Nat.mul_assoc] at a
    exact a
  exact ⟨growth N (depth u),depth u,index N W,3*u,4*L N,2*reserve N,
    growth_ok _ _,pk,root_ok pk,Nat.le_trans hops (Nat.pow_le_pow_left
      (Select49.ceil pb (Nat.lt_of_lt_of_le (reserve_pos N) ok) low) _),
    fast hn up ok ul top,grid_low,Nat.mul_pos (Nat.pow_pos up) (Nat.mul_pos pd up),
    slack pu,upperLoss ul⟩
end Pure56
