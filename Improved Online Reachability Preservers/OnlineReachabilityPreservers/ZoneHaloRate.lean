import OnlineReachabilityPreservers.ZoneHaloOutput

/-! Uniform constants for the square-root logarithmic dependence on the budget parameter. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

def root (r : ℕ) := Nat.sqrt (Nat.log 2 r) + 1

theorem binary {r d u : ℕ} (le : u ≤ d*r^2) :
    root u ≤ (Nat.log 2 d + 4)*root r := by
  have power : u ≤ 2^(Nat.log 2 d+1 + (Nat.log 2 r+1)*2) := by
    rw [pow_add,pow_mul]
    exact le.trans (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le 2))
  have upper := Nat.log_mono_right (b:=2) power
  rw [Nat.log_pow (by decide : 1 < 2)] at upper
  have below : Nat.log 2 r < root r * root r := Nat.lt_succ_sqrt _
  have pos : 1 ≤ root r * root r := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change (Nat.log 2 u).sqrt + 1 ≤ _
  apply Nat.sqrt_lt.mpr
  let K := Nat.log 2 d + 4
  calc
    _ < K*(root r * root r) := by
      have : Nat.log 2 d ≤ Nat.log 2 d * (root r * root r) :=
        Nat.le_mul_of_pos_right _ pos
      unfold K
      rw [add_mul]
      omega
    _ ≤ K*K*(root r * root r) := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (by unfold K;omega))
    _ = _ := by unfold K;ring

def constant :=
  (fixed+2*(fee+(2+fee*flatCost 1)*RowBand.loss 7 1)) *
    (Nat.log 2 (4*Tail.scale 3*fee)+4)

theorem rate {s r : ℕ} (le : s ≤ r^2) : cost s ≤ constant * root r := by
  let H := height (2*(Tail.scale 3*s))
  have ph : 0 < H := Nat.succ_pos _
  have top : H ≤ (Nat.log 2 (4*Tail.scale 3*fee)+4)*root r :=
    binary (d:=4*Tail.scale 3*fee)
      (le_trans (show 2*(2*(Tail.scale 3*s)*fee) = 4*Tail.scale 3*fee*s by ring).le
        (Nat.mul_le_mul_left _ le))
  rw [constant,mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ top)
  rw [add_mul,mul_assoc 2]
  apply max_le
  · exact (Nat.le_mul_of_pos_right _ ph).trans (Nat.le_add_right ..)
  refine (Nat.mul_le_mul_left 2 ?_).trans (Nat.le_add_left ..)
  rw [add_mul]
  apply max_le
  · exact (Nat.le_mul_of_pos_right _ ph).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  rw [mul_right_comm _ (RowBand.loss 7 1) H,add_mul]
  apply Nat.mul_le_mul_right
  apply max_le
  · exact (Nat.le_mul_of_pos_right _ ph).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  change fee * flatCost H ≤ fee * flatCost 1 * H
  unfold flatCost
  exact le_of_eq (by ring)

end OnlineReachabilityPreservers.SevenRanks
