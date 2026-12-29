prelude
import HostSample
namespace Rounding
open JointCover Sample

def fall (B : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,x => x*B*fall B k (x-1)

theorem increment (B x k : Nat) :
    fall B (k+1) (x+1) = fall B (k+1) x + (k+1)*B*fall B k x := by
  induction k generalizing x with
  | zero => simp [fall,Nat.add_mul]
  | succ k ih =>
    cases x with
    | zero => simp [fall]
    | succ x =>
      have step (i n : Nat) : fall B (i+1) (n+1) = (n+1)*B*fall B i n := rfl
      rw [step (k+1),step (k+1),Nat.add_mul (x+1) 1, Nat.one_mul,Nat.add_mul ]
      conv => lhs; lhs; rhs; rw [ih,Nat.add_comm]
      rw [Nat.mul_add]
      rw [show (x+1)*B*((k+1)*B*fall B k x) = (k+1)*B*fall B (k+1) (x+1) by
        rw [fall,Nat.add_sub_cancel]; ac_rfl]
      rw [Nat.add_mul (k+1) 1,Nat.one_mul,Nat.add_mul ((k+1)*B) B]
      ac_rfl

theorem tangent (a b k : Nat) :
    a^(k+1)+(k+1)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ _ (k+1),Nat.pow_succ (a+b) (k+1),Nat.mul_add _ a b,
      Nat.add_mul (k+1) 1,Nat.one_mul,Nat.add_mul,← Nat.add_assoc]
    apply Nat.add_le_add
    · apply Nat.le_trans _ (Nat.mul_le_mul_right a ih)
      rw [Nat.add_mul _ _ a,Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl)
    · rw [Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

theorem floor_bound {B c k x : Nat} (hk : k ≤ x)
    (h : 21*c ≤ 20*(x-k)*B) :
    (21*c)^k ≤ 20^k*fall B k x := by
  induction k generalizing x with
  | zero => simp [fall]
  | succ k ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [Nat.succ_sub_succ_eq_sub] at h
      rw [fall,Nat.add_sub_cancel,Nat.pow_succ,Nat.pow_succ]
      have hb := Nat.le_trans h (Nat.mul_le_mul_right B
        (Nat.mul_le_mul_left 20 (by omega : x-k ≤ x+1)))
      exact Nat.le_trans (Nat.mul_le_mul (ih (by omega) h) hb) (Nat.le_of_eq (by ac_rfl))

theorem tail_factor {B C j x : Nat} (hc : 400*j ≤ C) (hx : 11*C < 10*x) :
    2^j*(20^(20*j)*(C*B)^(20*j)) ≤ 20^(20*j)*fall B (20*j) x := by
  apply Nat.le_trans _ (floor_bound (c := C*B) (by omega) (by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right B (by omega)))
  rw [Nat.mul_pow 21,← Nat.mul_assoc,Nat.pow_mul 20,Nat.pow_mul 21,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
end Rounding
