prelude
import Together49
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49
variable {u x N t P : Nat}
theorem last (p : Nat → Prop) (h : p 0) (n : Nat) :
    ∃ i, i ≤ n ∧ p i ∧ (i=n ∨ ¬p (i+1)) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,h,.inl rfl⟩
  | succ n ih =>
    by_cases e : p (n+1)
    · exact ⟨_,Nat.le_refl _,e,.inl rfl⟩
    obtain ⟨i,a,b,c⟩ := ih
    exact ⟨i,by omega,b,.inr (c.elim (fun z => z.symm ▸ e) id)⟩

theorem root (N k : Nat) (p : 0<k) : ∃ x, x^k≤N ∧ N<(x+1)^k := by
  obtain ⟨x,_,a,b⟩ := last (fun i => i^k≤N) (by simp [Nat.zero_pow p]) N
  refine ⟨x,a,?_⟩
  rcases b with rfl|e
  · exact Nat.le_trans (Nat.le_refl _) (Nat.le_self_pow (Nat.ne_of_gt p) _)
  · exact Nat.lt_of_not_ge e

structure Scale (N t P u x : Nat) : Prop where
  two : 2≤u
  le : u≤t
  big : P≤x
  base : 32≤P
  low : x^(20*u)≤N
  high : N<(x+1)^(20*u)
  stop : u=t ∨ N<P^(20*(u+1))

theorem schedule (hn : 0<N) (ht : 2≤t) (hp : 32≤P) (test : P^40≤N) :
    ∃ u x, Scale N t P u x := by
  obtain ⟨u,a,b,c⟩ := last (fun j => P^(20*j)≤N) (by simp;exact hn) t
  have e : 2≤u := by
    rcases c with rfl|w
    · exact ht
    apply Classical.byContradiction
    intro d
    exact w (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) test)
  obtain ⟨x,d,f⟩ := root N (20*u) (by omega)
  have g := (Nat.pow_lt_pow_iff_left (by omega : 20*u≠0)).mp (Nat.lt_of_le_of_lt b f)
  exact ⟨u,x,e,a,by omega,hp,d,f,c.imp_right Nat.lt_of_not_ge⟩

namespace Scale
theorem large (z : Scale N t P u x) : 32≤x := Nat.le_trans z.base z.big
theorem digits (z : Scale N t P u x) (hn : 0<N) : u≤N.log2+1 := by
  have a : 2^u ≤ N := Nat.le_trans (Nat.pow_le_pow_left (by have := z.large;omega) _)
    (Nat.le_trans (Nat.pow_le_pow_right (by have := z.large;omega) (by omega)) z.low)
  exact Nat.le_succ_of_le ((Nat.le_log2 (Nat.ne_of_gt hn)).mpr a)
theorem raised (z : Scale N t P u x) : N ≤ x^(24*u) := by
  have b := z.large
  have a : (x+1)^5 ≤ x^6 := by
    apply Nat.le_trans (Nat.pow_le_pow_left (show x+1≤2*x by omega) _)
    rw [Nat.mul_pow,Nat.pow_succ x 5,Nat.mul_comm (x^5)]
    exact Nat.mul_le_mul_right _ b
  apply Nat.le_trans (Nat.le_of_lt z.high)
  rw [show 20*u=5*(4*u) by omega,show 24*u=6*(4*u) by omega,Nat.pow_mul,Nat.pow_mul x]
  exact Nat.pow_le_pow_left a _
theorem budget (z : Scale N t P u x) (hn : 0<N) :
    ∃ b, b^t≤N ∧ x^20≤b*P^40 := by
  rcases z.stop with e|a
  · refine ⟨x^20,by rw [← Nat.pow_mul,←e];exact z.low,
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := z.base;omega))⟩
  have b : (x^20)^u ≤ (P^40)^u := by
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.le_trans z.low (Nat.le_trans (Nat.le_of_lt a)
      (Nat.pow_le_pow_right (by have := z.base;omega) (by have := z.two;omega)))
  exact ⟨1,by rw [Nat.one_pow];exact hn,by rw [Nat.one_mul];exact (Nat.pow_le_pow_iff_left (by have := z.two;omega : u≠0)).mp b⟩
end Scale
end Prose51
