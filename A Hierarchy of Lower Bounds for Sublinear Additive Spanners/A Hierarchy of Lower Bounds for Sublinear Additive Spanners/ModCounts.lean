import Alphabet
import Unique41
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

open Hierarchy Ports

def need (h k : ℕ) := 2*(2^k*(h+9))+3

def index (h : ℕ) : ℕ → ℕ
  | 0 => h+3
  | k+1 => 2*(index h k+3)

theorem order (h k : ℕ) : index h k + 6 ≤ 2^k*(h+9) ∧
    2^k*h ≤ index h k := by
  induction k with
  | zero => simp [index]
  | succ k ih => rw [index,pow_succ,Nat.mul_assoc,Nat.mul_assoc,mul_left_comm _ 2,
      mul_left_comm _ 2 h];omega

theorem fits (h k : ℕ) : index h (k+1)+1+cost (h+6) k ≤ cost (h+6) (k+1) := by
  have g := (order h (k+1)).1
  have e : 2^(k+1)*2-1=2^(k+1)+(2^(k+1)-1) := by
    have : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
    omega
  unfold cost
  rw [show h+6+3=h+9 by omega]
  rw [pow_succ 2 (k+1),e,Nat.add_mul]
  omega

theorem family (hl : 2 ≤ l) (u : (l+2)^need h k ≤ m) :
    ∃ n q, Counts l (k+1) n (m^index h k) q ∧
      n ≤ m^cost (h+6) k ∧ m^demand h k ≤ q := by
  have hm : 0<m := lt_of_lt_of_le (by positivity) u
  have z : 2*l+1 ≤ m := by
    have g := (Nat.pow_le_pow_right (by omega : 0<l+2) (show 2 ≤ need h k by unfold need;omega)).trans u
    nlinarith
  induction k with
  | zero =>
    have p : (l+2)^(2*h+3) ≤ m := by
      apply le_trans _ u
      apply Nat.pow_le_pow_right (by omega)
      simp only [need,pow_zero,one_mul];omega
    let F := dense hl p
    have : NeZero F.modulus := ⟨(Nat.pow_pos hm).ne'⟩
    refine ⟨_,_,Counts.base F,?_,?_⟩
    · change (l+1)*m^(h+3) ≤ _
      rw [show cost (h+6) 0=6+(h+3) by simp [cost];omega,pow_add _ 6]
      exact Nat.mul_le_mul_right _ (le_trans (by omega : l+1 ≤ m) (Nat.le_self_pow (by decide) m))
    change m^(h+3)*Fintype.card (Label (dense hl p)) ≥ _
    rw [count,← pow_add]
    apply Nat.pow_le_pow_right hm
    simp [demand];omega
  | succ k ih =>
    have o := order h k
    have c : need h k ≤ need h (k+1) := by
      unfold need;rw [pow_succ, Nat.mul_assoc,mul_left_comm (2^k) 2];omega
    have p : (l+2)^(2*index h k+3) ≤ m :=
      (Nat.pow_le_pow_right (by omega : 0<l+2)
        (le_trans (by unfold need;omega : 2*index h k+3 ≤ need h k) c)).trans u
    obtain ⟨n,q,a,b,w⟩ := ih ((Nat.pow_le_pow_right (by omega) c).trans u)
    let F := dense hl p
    have : NeZero F.modulus := ⟨(Nat.pow_pos hm).ne'⟩
    have eq : F.modulus*F.modulus = m^index h (k+1) := by
      change m^(index h k+3)*m^(index h k+3) = _
      rw [index,two_mul,← pow_add]
    rw [← count hl p] at a
    have g := Counts.stage F a
    rw [eq] at g
    refine ⟨_,_,g,?_,?_⟩
    · have r := Nat.pow_pos (n:=cost (h+6) k) hm
      let v := m^index h (k+1)
      calc
        _ ≤ 2*v*m^cost (h+6) k+(2*l-1)*(v*m^cost (h+6) k) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ r) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
        _ = (2*l+1)*(v*m^cost (h+6) k) := by rw [mul_assoc,← add_mul,show 2+(2*l-1)=2*l+1 by omega]
        _ ≤ m*(v*m^cost (h+6) k) := Nat.mul_le_mul_right _ z
        _ ≤ _ := by unfold v;rw [← mul_assoc,mul_comm m,← pow_succ,← pow_add]
                    exact Nat.pow_le_pow_right hm (fits h k)
    apply le_trans _ (Nat.mul_le_mul_left _ w)
    rw [← pow_add]
    apply Nat.pow_le_pow_right hm
    have := (order h (k+1)).2
    unfold demand
    rw [pow_succ 2 (k+1),Nat.mul_assoc,mul_left_comm _ 2 h];omega
end Radix
end
