prelude
import Conditional54
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

variable {C : Nat}

def select (N ell C : Nat) := max 1 (dial 16 ell (L N) / C)

theorem selector (hc : 0<C) (he : 0<ell) :
    let j := dial 16 ell (L N)
    let k := select N ell C
    1 ≤ k ∧ k ≤ L N ∧ j+1 ≤ 2*(C*k) ∧ k^(C*k)≤ell := by
  let j := dial 16 ell (L N)
  have a := maximal 16 ell (L N) he
  have hj : j ≤ L N := a.1
  let k := select N ell C
  have low : 1 ≤ k := Nat.le_max_left _ _
  have high : k ≤ L N := Nat.max_le.mpr ⟨Nat.succ_pos _,Nat.le_trans (Nat.div_le_self _ _) hj⟩
  have more : j < (k+1)*C :=
    (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_of_le (Nat.le_max_right 1 _))
  have extra : j+1 ≤ 2*(C*k) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k C] at more
    have := Nat.le_mul_of_pos_right C low
    omega
  refine ⟨low,high,extra,?_⟩
  by_cases e : k=1
  · change k^(C*k)≤ell
    rw [e,Nat.one_pow];exact he
  have eq : k=j/C := Nat.max_eq_right (Nat.le_of_not_gt
    (fun z => e (Nat.max_eq_left (Nat.le_of_lt z))))
  have fit : C*k≤j := by rw [eq,Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have le : k≤j := Nat.le_trans (Nat.le_mul_of_pos_left _ hc) fit
  have big : k ≤ 480*16*j^22 := Nat.le_trans le
    (Nat.le_trans (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_left _ (by decide)))
  apply Nat.le_trans _ a.2.1
  apply Nat.le_trans (Nat.pow_le_pow_right low (Nat.le_trans fit (Nat.le_mul_of_pos_left j
    (by decide : 0<42))))
  exact Nat.pow_le_pow_left big _

theorem price_for_order {k j : Nat} (hn : 0<N) (hk : 1≤k)
    (stop : s < 66*(j+1) ∨ N < Q N A^(6144*(j+1)))
    (extra : j+1 ≤ 2*(C*k)) (hb : b^k≤N) :
    ∃ c, c^s≤N^(132*C) ∧ b ≤ c*overhead N A^C := by
  have pq : 0<Q N A := by unfold Q ExactOrder.overhead;omega
  have pp : 0<overhead N A := Nat.pow_pos (Nat.pow_pos pq)
  rcases stop with h|h
  · refine ⟨b,?_,Nat.le_mul_of_pos_right _ (Nat.pow_pos pp)⟩
    by_cases p : 0<b
    · apply Nat.le_trans _ (Nat.pow_le_pow_left hb _)
      apply stretch_exp p
      rw [Nat.mul_comm k,Nat.mul_assoc]
      omega
    · by_cases z : s=0
      · rw [z,Nat.pow_zero];exact Nat.pow_pos hn
      rw [show b=0 by omega,Nat.zero_pow (Nat.pos_of_ne_zero z)]
      exact Nat.zero_le _
  · refine ⟨1,by rw [Nat.one_pow];exact Nat.pow_pos hn,?_⟩
    rw [Nat.one_mul]
    apply (Nat.pow_le_pow_iff_left (by omega : k≠0)).mp
    apply Nat.le_trans hb
    apply Nat.le_trans (Nat.le_of_lt h)
    rw [←Nat.pow_mul]
    unfold overhead
    apply Nat.le_trans (stretch_exp (k:=96) (r:=128*(C*k)) pq (by omega))
    rw [Nat.pow_mul (Q N A^96)]
    exact Nat.le_refl _
end Transfer54
