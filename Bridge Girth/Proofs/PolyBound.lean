import PolyStart
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

open FiniteScope

def Bertrand := ∀ m : Nat, 0<m → ∃ q, Prime q ∧ m≤q ∧ q≤2*m

theorem parameter (ext : Bertrand) {n p : Nat} (hn : 0<n) :
    ∃ q, Prime q ∧ n≤q^3 ∧ p≤3*q^2 ∧ (q^3≤64*n ∨ q^2≤16*p) := by
  let fits := fun i : Nat => n≤i^3 ∧ p≤i^2
  have h : fits (n+p) := by
    have j := Nat.pow_le_pow_right (show 0<n+p by omega) (by decide : 1≤2)
    have k := Nat.pow_le_pow_right (show 0<n+p by omega) (by decide : 2≤3)
    rw [Nat.pow_one] at j
    unfold fits
    omega
  obtain ⟨m,⟨a,b⟩,s⟩ := Distance.leastSize fits _ h
  have pm : 0<m := by
    by_cases z : m=0
    · rw [z] at a;simp at a;omega
    omega
  obtain ⟨q,g,u,v⟩ := ext m pm
  have r := Nat.pow_le_pow_left u 2
  refine ⟨q,g,Nat.le_trans a (Nat.pow_le_pow_left u 3),by omega,?_⟩
  by_cases one : m=1
  · have z := Nat.pow_le_pow_left (by omega : q≤2) 3
    left;omega
  have lo : q≤4*(m-1) := by omega
  have e : ¬fits (m-1) := by
    intro t
    have := s _ t
    omega
  unfold fits at e
  by_cases c : n≤(m-1)^3
  · have j := Nat.pow_le_pow_left lo 2
    rw [Nat.mul_pow] at j
    right;omega
  have j := Nat.pow_le_pow_left lo 3
  rw [Nat.mul_pow] at j
  left;omega

theorem theorem11 (ext : Bertrand) {n p : Nat} {o : Bool} {T : Nat}
    (hn : 0<n) (hp : 0<p) (opt : Optimal o n p 2 T) :
    n^2*p^3≤1728*T^3 ∨ n^2*p≤144*T^2 := by
  obtain ⟨q,g,a,b,c⟩ := parameter (p:=p) ext hn
  haveI : NeZero q := ⟨by have := g.1;omega⟩
  obtain ⟨U,h,z⟩ := sampled g o a b
  have e := Nat.le_trans z (Nat.mul_le_mul_left (3*q) (opt.2 U (FiniteScope.original.mp h)))
  rcases c with d|d
  · left
    have t := Nat.pow_le_pow_left e 3
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_succ n 2] at t
    apply Nat.le_of_mul_le_mul_left _ hn
    have r := Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d))
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : n*(n^2*p^3)=n^2*n*p^3)) (Nat.le_trans r _)
    exact Nat.le_of_eq (by rw [show 1728=3^3*64 by decide];ac_rfl)
  right
  have t := Nat.pow_le_pow_left e 2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_succ p 1,Nat.pow_one] at t
  apply Nat.le_of_mul_le_mul_left _ hp
  have r := Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d))
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(n^2*p)=n^2*(p*p))) (Nat.le_trans r _)
  exact Nat.le_of_eq (by rw [show 144=3^2*16 by decide];ac_rfl)
end Bridge.Clean.Quadratic
