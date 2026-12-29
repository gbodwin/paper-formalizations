prelude
import Dial54
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

def overhead (N A : Nat) := (Q N A^96)^128

theorem stretch_exp {q m k r : Nat} (p : 0<q) (le : m≤k*r) : q^m ≤ (q^k)^r := by
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right p le

theorem convert_price (hn : 0<N)
    (stop : s < 66*(t+1) ∨ N < Q N A^(6144*(t+1))) (hb : b^(max 1 t) ≤ N) :
    ∃ c, c^s≤N^132 ∧ b ≤ c*overhead N A := by
  have pq : 0<Q N A := by unfold Q ExactOrder.overhead;omega
  have pp : 0<overhead N A := Nat.pow_pos (Nat.pow_pos pq)
  rcases stop with h|h
  · refine ⟨b,?_,Nat.le_mul_of_pos_right _ pp⟩
    by_cases p : 0<b
    · apply Nat.le_trans _ (Nat.pow_le_pow_left hb _)
      rw [←Nat.pow_mul]
      exact Nat.pow_le_pow_right p (by omega)
    · by_cases z : s=0
      · rw [z,Nat.pow_zero];exact Nat.pow_pos hn
      rw [show b=0 by omega,Nat.zero_pow (Nat.pos_of_ne_zero z)]
      exact Nat.zero_le _
  · refine ⟨1,by rw [Nat.one_pow];exact Nat.pow_pos hn,?_⟩
    rw [Nat.one_mul]
    apply (Nat.pow_le_pow_iff_left (by omega : max 1 t≠0)).mp
    apply Nat.le_trans hb
    apply Nat.le_trans (Nat.le_of_lt h)
    unfold overhead
    apply Nat.le_trans (stretch_exp (k:=96) (r:=128*max 1 t) pq (by omega))
    rw [Nat.pow_mul (Q N A^96)]
    exact Nat.le_refl _

def target (input : Graph N) (f s D A ell : Nat) (Y : Graph N) :=
  ∃ c, c^s ≤ N^132 ∧ Rounding.result id input Y f ell
    (N*f*c*overhead N A*factor N 1 D (rho N D))

theorem improve {Y : Graph N} {r : Nat} (hn : 0<N)
    (stop : s < 66*(t+1) ∨ N < Q N A^(6144*(t+1))) (hb : b^(max 1 t)≤N)
    (bound : r≤ell)
    (out : Rounding.result id input Y f r (N*f*b*factor N 1 D (rho N D))) :
    target input f s D A ell Y := by
  obtain ⟨c,hc,k⟩ := convert_price hn stop hb
  obtain ⟨nd,⟨sub,walk⟩,len⟩ := out
  refine ⟨c,hc,nd,⟨sub,?_⟩,Nat.le_trans len ?_⟩
  · intro F nf hk i j w p
    obtain ⟨l,z,e,a⟩ := walk F nf hk i j w p
    exact ⟨l,z,Nat.le_trans e (Nat.mul_le_mul_left _ bound),a⟩
  · rw [Nat.mul_assoc (N*f) c]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)
end Transfer54
