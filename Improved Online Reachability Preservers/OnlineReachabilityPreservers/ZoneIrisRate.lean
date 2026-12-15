import OnlineReachabilityPreservers.ZoneIrisOutput

/-! An absolute multiplier for the square-root logarithm. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (root binary flatCost)
def constant :=
  (fixed+2*(fee+(2+fee*flatCost 1)*RowBand.loss 8 1)) *
    (Nat.log 2 (4*Tail.scale 4*fee)+4)

theorem rate {s r : ℕ} (le : s ≤ r^2) : cost s ≤ constant * root r := by
  let H := height (2*(Tail.scale 4*s))
  have ph : 0 < H := Nat.succ_pos _
  have top : H ≤ (Nat.log 2 (4*Tail.scale 4*fee)+4)*root r :=
    binary (d:=4*Tail.scale 4*fee)
      (le_trans (show 2*(2*(Tail.scale 4*s)*fee) = 4*Tail.scale 4*fee*s by ring).le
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
  rw [mul_right_comm _ (RowBand.loss 8 1) H,add_mul]
  apply Nat.mul_le_mul_right
  apply max_le
  · exact (Nat.le_mul_of_pos_right _ ph).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  change fee * flatCost H ≤ fee * flatCost 1 * H
  unfold flatCost
  exact le_of_eq (by ring)

end OnlineReachabilityPreservers.EightRanks
