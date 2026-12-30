import Tower5
import Hierarchy.HighTheorem
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Hierarchy.Upper Fintype Finset Filter
variable {m k a b n x y C i j q : ℕ}

theorem slots (s : x+y≤n) :
    ∃ X Y : Finset (Fin n), X.card=x ∧ Y.card=y ∧ Disjoint X Y := by
  obtain ⟨X,h,e⟩ := exists_subset_card_eq (s:=univ (α:=Fin n)) (n:=x) (by simp;omega)
  have u : y ≤ (univ \ X).card := by rw [card_sdiff_of_subset h,e,card_univ,Fintype.card_fin];omega
  obtain ⟨Y,g,z⟩ := exists_subset_card_eq u
  exact ⟨X,Y,e,z,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (g b)).2 a)⟩

def reserve (γ C : ℕ) := (4*C)^γ
def fee (γ C : ℕ) := 2*((reserve γ C+1)*(reserve γ C+1))*γ
def tax (γ C : ℕ) := 8*(reserve γ C+1)*(reserve γ C+1)*fee γ C*γ^2

theorem requirements (hg : 0<γ) (hc : 0<C) (ht : γ+1≤t)
    (lo : (2*C*t)^γ ≤ n) (hi : n ≤ (4*C*t)^γ)
    (depth : a+b+1=γ) :
    t^(b+1)+t^(a+1) ≤ n ∧
    n≤reserve γ C*(t^(b+1)*t^a) ∧ n≤reserve γ C*(t^(a+1)*t^b) ∧
    2*((reserve γ C+1)*(reserve γ C+1))*(t^(b+1)*t^(a+1)*γ)≤fee γ C*(n*t) := by
  have pos : 0<t := by omega
  have e : 2*t^γ ≤ n := by
    rw [mul_pow] at lo
    exact (Nat.mul_le_mul_right _ ((show 2≤2*C by omega).trans (Nat.le_self_pow hg.ne' _))).trans lo
  have h : n ≤ reserve γ C*t^γ := by rwa [mul_pow] at hi
  have u := Nat.pow_le_pow_right pos (by omega : b+1≤γ)
  have w := Nat.pow_le_pow_right pos (by omega : a+1≤γ)
  refine ⟨by omega,?_,?_,?_⟩
  · rwa [← pow_add,show b+1+a=γ by omega]
  · rwa [← pow_add,show a+1+b=γ by omega]
  rw [← pow_add,show b+1+(a+1)=γ+1 by omega,pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left (fee γ C) (Nat.mul_le_mul_right t (show t^γ≤n by omega)))
  unfold fee;exact le_of_eq (by ring)

theorem ready {G : SimpleGraph (Fin n)} (hg : 0<γ) (hc : 0<C) (ht : γ+1≤t)
    (lo : (2*C*t)^γ ≤ n) (deg : ∀ z, n≤(C*G.degree z)^γ) :
    ∀ z, t+γ+1 ≤ (nbr (input G) univ z).card := by
  intro z
  have e : (nbr (input G) univ z).card = G.degree z := by
    rw [← G.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    rw [nbr,mem_filter,G.mem_neighborFinset]
    exact and_iff_right (mem_univ _)
  rw [e]
  have a := (Nat.pow_le_pow_iff_left hg.ne').mp (lo.trans (deg z))
  have : 2*t≤G.degree z := Nat.le_of_mul_le_mul_left (by rwa [mul_left_comm C,← mul_assoc]) hc
  omega
end Tower
end
