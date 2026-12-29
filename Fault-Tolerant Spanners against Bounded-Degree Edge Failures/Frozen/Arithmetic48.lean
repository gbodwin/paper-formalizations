prelude
import Rates48
namespace Gap48
open JointCover Corridor Event38 PairLaw
variable {r x n N : Nat}

structure Scale (r x N : Nat) : Prop where
  large : 1024 ≤ r
  dyadic : x = 2^r
  size : N = x^80

theorem Scale.big (s : Scale r x N) : 2^100 ≤ x := by
  rw [s.dyadic]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) s.large)
theorem Scale.pos (s : Scale r x N) : 0 < x := Nat.lt_of_lt_of_le (by decide) s.big
theorem Scale.logs (s : Scale r x N) : N.log2 = 80*r ∧ r ≤ x := by
  rw [s.size,s.dyadic,←Nat.pow_mul,Nat.log2_two_pow,Nat.mul_comm]
  exact ⟨rfl, Nat.le_of_lt Nat.lt_two_pow_self⟩

theorem Scale.floor (s : Scale r x N) : 216*Sharp.floorDeg Sharp.K N ≤ x^9 := by
  have e : Sharp.floorDeg Sharp.K N ≤ x^8 := by
    unfold Sharp.floorDeg
    apply Nat.max_le.mpr
    constructor
    · rw [s.logs.1,Nat.pow_succ x 7]
      have m := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (Nat.le_trans (by decide : 4 ≤ 2^100) s.big) 7)
      have := s.logs.2
      have := s.pos
      omega
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 14≤100))
        (Nat.le_trans s.big (Nat.le_self_pow (by decide) _))
    · have c : 5*2^Sharp.K ≤ 2^(3+Sharp.K) := by
        rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by decide)
      refine Nat.le_trans (Nat.pow_le_pow_left c 2) ?_
      rw [s.dyadic,←Nat.pow_mul,←Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_trans (by decide : (3+Sharp.K)*2 ≤ 1024*8) (Nat.mul_le_mul_right _ s.large)
  rw [Nat.pow_succ x 8,Nat.mul_comm (x^8)]
  exact Nat.mul_le_mul (Nat.le_trans (by decide) s.big) e

theorem Scale.window (s : Scale r x N) (lo : x^10 ≤ n) (hi : n ≤ N) :
    Window n N (x^10) 60 16 (x^10) (6*n) := by
  have p := s.pos
  refine calibrate (A:=1) (t:=8) (Nat.lt_of_lt_of_le (Nat.pow_pos p) lo) hi
    (Nat.le_refl n) (by simp) (by decide) ?_ (by omega) ?_ ?_
  · exact Nat.le_trans (Nat.le_trans (by decide) s.big) (Nat.le_self_pow (by decide) _)
  · rw [Nat.mul_one];exact Nat.le_trans s.floor (Nat.pow_le_pow_right p (by decide))
  · rw [←Nat.pow_mul];exact Nat.le_trans hi (Nat.le_of_eq s.size)

theorem Scale.cost (s : Scale r x N) : Duo47.cost N 16 ≤ 2^24*x := by
  unfold Duo47.cost WalkMix.costLimit WalkMix.allowance LocalGraph.cap LocalGraph.bits
  rw [s.logs.1]
  have := s.logs.2
  have := s.pos
  omega

theorem Scale.bar (s : Scale r x N) {L : Nat} (h : x^30*x^30*x^15 < L) :
    x^30*x^30*(x^10*Duo47.cost N 16)<L := by
  apply Nat.lt_of_le_of_lt _ h
  rw [Nat.pow_add x 10 5]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [Nat.pow_succ x 4]
  exact Nat.le_trans s.cost (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.le_trans (by decide) s.big) (Nat.le_self_pow (by decide) _)))
end Gap48
