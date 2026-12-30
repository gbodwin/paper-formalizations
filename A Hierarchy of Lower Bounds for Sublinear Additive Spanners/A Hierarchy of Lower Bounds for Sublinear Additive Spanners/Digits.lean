import UnequalFit
import Hierarchy.Scale
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

abbrev Vec (h m : ℕ) := Fin h → Fin m

def read (x : Vec h m) (i : ℕ) := if w : i<h then (x ⟨i,w⟩).val else 0

def mass (x : Vec h m) := ∑ j, (x j).val^2

def word (l : ℕ) (x : Vec h m) : ℕ → ℕ
  | 0 => mass x + 1
  | j+1 => read x j + ((l+1)*m)*word l x j

theorem bounds (x : Vec h m) (hm : 0<m) (l k : ℕ) :
    0 < word l x k ∧ word l x k < ((l+1)*m)^k * ((h+2)*m^2) := by
  induction k with
  | zero =>
    have a : mass x ≤ ∑ _ : Fin h, m^2 :=
      sum_le_sum fun j _ => Nat.pow_le_pow_left (x j).isLt.le _
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    rw [word,pow_zero,one_mul,Nat.add_mul]
    have : 0 < m^2 := by positivity
    omega
  | succ i ih =>
    have a : read x i < m := by unfold read;split;exact Fin.isLt _;exact hm
    have b : m ≤ (l+1)*m := by rw [Nat.add_mul];simp
    have z := Nat.mul_le_mul_left ((l+1)*m) ih.2
    rw [Nat.mul_succ,← mul_assoc,← pow_succ'] at z
    rw [word]
    exact ⟨by have := Nat.mul_pos (hm.trans_le b) ih.1;omega,by omega⟩

theorem peel {a b c d r : ℕ} (z : a+r*b=c+r*d) (u : a<r) (v : c<r) :
    a=c ∧ b=d := by
  have q := congrArg (fun n => n%r) z
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at q
  rw [q] at z
  exact ⟨q,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel z)⟩

theorem recover (x : Vec h m) (f : Fin t → Vec h m) (hm : 0<m) (ht : t ≤ l) (hk : k ≤ h)
    (e : ∑ j, word l (f j) k = t * word l x k) :
    (∑ j, mass (f j)) = t * mass x ∧
      ∀ i : Fin h, i.val<k → (∑ j, (f j i).val) = t*(x i).val := by
  induction k with
  | zero =>
    simp only [word,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,Nat.mul_add] at e
    exact ⟨by omega,fun i g => by omega⟩
  | succ k ih =>
    have u : (∑ j, read (f j) k) ≤ ∑ _ : Fin t, m :=
      sum_le_sum fun j _ => by rw [read,dite_eq_left (show k<h from hk)];exact Fin.isLt _ |>.le
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
    have v := Nat.mul_lt_mul_of_pos_right (show t<l+1 by omega) hm
    have z : t * read x k ≤ t*m := by
      rw [read,dite_eq_left (show k<h from hk)];exact Nat.mul_le_mul_left _ (Fin.isLt _).le
    simp only [word,sum_add_distrib,← Finset.mul_sum,Nat.mul_add] at e
    rw [Nat.mul_left_comm t ((l+1)*m)] at e
    obtain ⟨a,b⟩ := peel e (u.trans_lt v) (z.trans_lt v)
    obtain ⟨p,r⟩ := ih (by omega) b
    refine ⟨p,fun i g => ?_⟩
    by_cases s : i.val<k
    · exact r i s
    have y : i=⟨k,hk⟩ := Fin.ext (by simp;omega)
    rw [y];simpa only [read,dite_eq_left (show k<h from hk)] using a
end Radix
end
