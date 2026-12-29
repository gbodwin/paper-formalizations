prelude
import Scalar
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n : Nat}
def sq (x : Int) := x.natAbs*x.natAbs
def size (w : E n → Int) := mass (allPairs n) fun e => sq (w e)
def mom (w : E n → Int) (k : Nat) := mass (samples n 3) fun f => (sum w f).natAbs^(2*k)

theorem term (w : E n → Int) (e : E n) (k : Nat) :
    (Z (samples n 3) fun f => coin f e * w e * sum w f ^ (2*k+1)).natAbs ≤
    sq (w e) * (36*(k+1)*mom w k) := by
  let g := fun f => w e * sum w f ^ (2*k+1)
  rw [← Int.sub_zero (Z _ _),← cancel g e,← sub]
  let c := sq (w e)*(12*(k+1))
  let U := fun f => (sum w f).natAbs^(2*k)
  have ht (f : State n) :
      (coin f e * w e * sum w f ^ (2*k+1) - coin f e * g (erase e f)).natAbs ≤
        c * (U f + U (erase e f)) := by
    unfold g
    rw [← Int.mul_assoc (coin f e),← Int.mul_sub,Int.natAbs_mul,Int.natAbs_mul]
    have he : (coin f e).natAbs ≤ 2 := by unfold coin; split <;> decide
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ he)
      (variation (sum w f) (sum w (erase e f)) (2*k)))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (show 2*k+1 ≤ 2*(k+1) by omega) (change_one w f e))))
    exact Nat.le_of_eq (by unfold c sq U;rw [show 12=2*2*3 by decide];ac_rfl)
  apply Nat.le_trans (triangle _ _)
  apply Nat.le_trans (mono (fun f _ => ht f))
  rw [WalkMix.left,mplus]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (erase_cost U e) _))
  rw [show ∀ a : Nat, a+2*a=3*a from fun a => by omega]
  exact Nat.le_of_eq (by unfold mom c U;rw [show 36=12*3 by decide];ac_rfl)

theorem even_abs (x : Int) (k : Nat) : (↑(x.natAbs^(2*k)) : Int) = x^(2*k) := by
  rw [Nat.pow_mul,Int.pow_mul,Nat.pow_two,Int.natCast_pow,Int.natAbs_mul_self]
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem recurrence_scalar (w : E n → Int) (k : Nat) :
    mom w (k+1) ≤ (36*(k+1)*size w)*mom w k := by
  have he (f) : (↑((sum w f).natAbs^(2*(k+1))) : Int) =
      Z (allPairs n) (fun e => coin f e*w e * sum w f ^(2*k+1)) := by
    rw [even_abs,show 2*(k+1)=2*k+1+1 by omega,Int.pow_succ,right,Int.mul_comm];rfl
  rw [← Int.natAbs_natCast (mom _ _)]
  unfold mom
  rw [TraceBound.cast,congrZ (fun f _ => he f),swap (samples n 3) (allPairs n)
    (fun f e => coin f e*w e * sum w f ^ (2*k+1))]
  apply Nat.le_trans (triangle _ _)
  apply Nat.le_trans (mono fun e _ => term w e k)
  rw [mscale];exact Nat.le_of_eq (by unfold size mom;ac_rfl)

theorem scalar (w : E n → Int) (k : Nat) :
    mom w k ≤ (samples n 3).length * (36*k*size w)^k := by
  induction k with
  | zero => simp [mom,mconst]
  | succ k ih =>
    apply Nat.le_trans (recurrence_scalar w k)
    apply Nat.le_trans (Nat.mul_le_mul_left _ ih)
    rw [Nat.pow_succ _ k]
    rw [Nat.mul_comm (36*(k+1)*size w),Nat.mul_assoc (samples _ _).length]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _))
end Sharp
