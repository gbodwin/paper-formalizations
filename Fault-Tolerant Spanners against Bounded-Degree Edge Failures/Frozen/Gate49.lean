prelude
import Repair49
namespace Select49
open JointCover Coordinate Event38 Duo47 Corrected Branch38
variable {r x N : Nat}

theorem logroom (s : Gap48.Scale r x N) : N.log2≤x := by
  have grow (i : Nat) (a : 1024≤i) : 80*i≤2^i := by
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases u : 1024≤k
      · rw [Nat.pow_succ];have := ih u;omega
      have z : 2^20 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [s.logs.1,s.dyadic]
  exact grow _ s.large

theorem base (s : Gap48.Scale r x N) : x^9 ≤ floorLoad (x^10) N.log2 := by
  have b : 0<N.log2 := by rw [s.logs.1];have := s.large;omega
  apply Nat.le_of_mul_le_mul_left _ b
  apply Nat.le_trans _ (floor_ok b)
  rw [Nat.pow_succ x 9,Nat.mul_comm (x^9)]
  exact Nat.mul_le_mul_right _ (logroom s)

theorem gate (s : Gap48.Scale r x N) :
    96*(N.log2*60)*20*(fee N (x^10) N.log2 Gap48.H)*cost N 18 ≤ x^5 := by
  have p := s.pos
  have e := s.logs.2
  have d : cost N 18 ≤ 2^24*x := by
    unfold cost WalkMix.costLimit WalkMix.allowance LocalGraph.cap LocalGraph.bits
    rw [s.logs.1]
    omega
  have c : fee N (x^10) N.log2 Gap48.H ≤ (2^7*x)*(2^51*x) := by
    rw [fee,s.logs.1]
    change max _ (Gap48.fee r N x) ≤ _
    rw [Nat.max_eq_right (Gap48.budget s).2.1,Gap48.pricing s]
    apply Nat.mul_le_mul
    · omega
    · unfold Gap48.H;omega
  calc
    _ ≤ 96*(x*60)*20*((2^7*x)*(2^51*x))*(2^24*x) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (logroom s)))) c) d
    _ = (96*60*20*2^7*2^51*2^24)*(x*x*x*x) := by ac_rfl
    _ ≤ x*(x*x*x*x) := Nat.mul_le_mul_right _ (Nat.le_trans
      (by decide : 96*60*20*2^7*2^51*2^24 ≤ 2^120)
      (by rw [s.dyadic];exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) s.large)))
    _ = x^5 := by rw [Nat.pow_succ x 4,Nat.pow_succ x 3,Nat.pow_succ x 2,Nat.pow_two];ac_rfl
end Select49
