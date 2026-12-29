prelude
import Finish53
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

def stretch (D t : Nat) := (480*D*t^22)^(42*t)
def dial (D ell : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if stretch D (t+1) ≤ ell then t+1 else dial D ell t

theorem maximal (D ell m : Nat) (he : 0<ell) :
    let t := dial D ell m
    t ≤ m ∧ stretch D t ≤ ell ∧ ∀ j ≤ m, stretch D j ≤ ell → j ≤ t := by
  induction m with
  | zero => simp [dial,stretch];exact he
  | succ m ih =>
    rw [dial]
    split
    next h => exact ⟨Nat.le_refl _,h,fun _ a _ => a⟩
    next h =>
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
      intro j jm hj
      exact ih.2.2 _ (by by_cases e : j=m+1;exact False.elim (h (e ▸ hj));omega) hj

def Q (N A : Nat) := ExactOrder.overhead (L N) A

theorem bridge (hn : 0<N) (ht : 0<t) (ch : mode D β)
    (slack : 66*t ≤ s) (fit : Q N A^(6144*t)≤N)
    (hi : ExactOrder.Hypothesis N s A ell) :
    t ≤ L N ∧ stretch D t ≤ ell := by
  have cap : ExactOrder.overhead (N.log2+1) A^(2048*(3*t)) ≤ N := by
    rw [show 2048*(3*t)=6144*t by omega];exact fit
  have digits := ExactOrder.cap_digits rfl cap
  have forced := ExactOrder.pointwise_floor hn (by omega : 0<3*t) digits (by omega) cap hi
  have c : 480*D ≤ (3*t+2)^14 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left (by omega : 2≤3*t+2) _)
    unfold mode at ch;omega
  have p : 480*D*t^22 ≤ (3*t+2)^36 := by
    rw [show 36=14+22 by decide,Nat.pow_add]
    exact Nat.mul_le_mul c (Nat.pow_le_pow_left (by omega) _)
  refine ⟨by unfold L;omega,Nat.le_trans (Nat.pow_le_pow_left p _) ?_⟩
  rw [← Nat.pow_mul,show 36*(42*t)=504*(3*t) by omega]
  exact forced

theorem stopping (hn : 0<N) (he : 0<ell) (ch : mode D β)
    (hi : ExactOrder.Hypothesis N s A ell) :
    let t := dial D ell (L N)
    s < 66*(t+1) ∨ N < Q N A^(6144*(t+1)) := by
  let t := dial D ell (L N)
  by_cases h : 66*(t+1)≤s
  · right
    apply Nat.lt_of_not_ge
    intro fit
    obtain ⟨d,p⟩ := bridge hn (Nat.succ_pos t) ch h fit hi
    exact Nat.not_succ_le_self t ((maximal D ell (L N) he).2.2 _ d p)
  exact .inl (Nat.lt_of_not_ge h)
end Transfer54
