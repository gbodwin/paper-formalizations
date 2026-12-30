import Unweighted
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Fintype Radix
variable {m k : ℕ}

theorem cheap {p v b : ℕ} (hl : 2≤l) (hv : 0<v) (e : b≤v)
    (a : (4*l+4)^(k+2)≤m) :
    2*p+((2*l-1)*(p*v)+l*(p*(b+b))*(1*(2*l-1)^(k+1)-1)) ≤ m*(p*v) := by
  let t := (2*l-1)^(k+1)
  have hp : 0<t := Nat.pow_pos (by omega)
  have h : (4*l+4)*t ≤ m := by
    rw [pow_succ' _ (k+1)] at a
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) a
  calc
    _ ≤ 2*p*v+(2*l*(p*v)+l*(p*(v+v))*t) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add e e)))
            (by rw [one_mul];exact Nat.sub_le _ _)))
    _ = (2+2*l+2*l*t)*(p*v) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by nlinarith) h)

def capacity (h k : ℕ) := need h k + (k+2)
theorem uniqueFamily (hl : 2≤l) (u : (4*l+4)^capacity h k ≤ m) :
    ∃ (X V : Type) (_ : Fintype X) (_ : Fintype V) (q : ℕ),
      Realizes l k V X q ∧ card X=m^index h k ∧ card V ≤ m^Hierarchy.cost (h+6) k ∧
      m^demand h k≤q := by
  have hm : 0<m := lt_of_lt_of_le (by positivity) u
  induction k with
  | zero =>
    let b := m^index h 0
    refine ⟨Fin b,Bool × Fin b,inferInstance,inferInstance,_,initial _ _,card_fin _,?_,?_⟩
    · rw [card_prod,card_bool,card_fin,show Hierarchy.cost (h+6) 0=6+index h 0 by
        simp [Hierarchy.cost,index];omega,pow_add]
      apply Nat.mul_le_mul_right
      have g : 4*l+4≤m :=
        (Nat.le_self_pow (by unfold capacity;omega : capacity h 0≠0) _).trans u
      exact le_trans (by omega : 2≤m) (Nat.le_self_pow (by decide) _)
    rw [card_fin]
    unfold b
    rw [← pow_add]
    apply Nat.pow_le_pow_right hm
    simp [index,demand];omega
  | succ k ih =>
    have o := Radix.order h k
    have c : need h k ≤ need h (k+1) := by
      unfold need;rw [pow_succ,Nat.mul_assoc,mul_left_comm (2^k) 2];omega
    have small : (4*l+4)^capacity h k ≤ m :=
      (Nat.pow_le_pow_right (by omega : 0<4*l+4) (by unfold capacity;omega)).trans u
    have g : (l+2)^(2*index h k+3) ≤ m :=
      (Nat.pow_le_pow_left (by omega : l+2 ≤ 4*l+4) _).trans
        ((Nat.pow_le_pow_right (by omega : 0<4*l+4) (by unfold capacity need;omega)).trans small)
    obtain ⟨X,V,cx,cv,q,s,n,b,f⟩ := ih small
    let F := dense hl g
    let p : Label F ≃ X := Fintype.equivOfCardEq ((Radix.count hl g).trans n.symm)
    have e : card X≤card V := by
      obtain ⟨a,_⟩ := s
      exact card_le_of_injective _ a.injective
    have pos : 0<card V := lt_of_lt_of_le (by rw [n];positivity) e
    let : Inhabited V := ⟨Classical.choice (card_pos_iff.mp pos)⟩
    have eq : F.modulus*F.modulus = m^index h (k+1) := by
      change m^(index h k+3)*m^(index h k+3) = _
      rw [index,two_mul,← pow_add]
    refine ⟨_,_,inferInstance,inferInstance,_,recurse F hl p s,by simpa [Site] using eq,?_,?_⟩
    · rw [Unequal.count,eq]
      apply le_trans (cheap hl pos ((card_congr p).le.trans e)
        ((Nat.pow_le_pow_right (by omega) (by unfold capacity;omega)).trans small))
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
      rw [← mul_assoc,mul_comm m,← pow_succ,← pow_add]
      exact Nat.pow_le_pow_right hm (fits _ _)
    rw [eq]
    apply le_trans _ (Nat.mul_le_mul_left _ f)
    rw [← pow_add]
    apply Nat.pow_le_pow_right hm
    have := (Radix.order h (k+1)).2
    unfold demand
    rw [pow_succ 2 (k+1),Nat.mul_assoc,mul_left_comm _ 2 h];omega
end Tower
end
