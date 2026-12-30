import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
set_option autoImplicit false
namespace Retained22
variable {X Y S T : Type}

/-- A fixed product start, and the two alternating labels. Every
child port pair selected by the fixed permutations is retained. -/
def Good (A : Finset (S × T)) (p : X ≃ S) (q : Y ≃ T) :=
  {b : X × Y // (p b.1,q b.2) ∈ A}

def bijection (A : Finset (S × T)) (p : X ≃ S) (q : Y ≃ T) :
    Good A p q ≃ ↥A where
  toFun a := ⟨(p a.val.1,q a.val.2),a.property⟩
  invFun a := ⟨(p.symm a.val.1,q.symm a.val.2),by simp⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv a := by apply Subtype.ext; simp

noncomputable instance finiteGood (A : Finset (S × T)) (p : X ≃ S) (q : Y ≃ T) :
    Fintype (Good A p q) := Fintype.ofEquiv _ (bijection A p q).symm

/-- Exact for each pair of permutations, hence also when both are the
same permutation. No independence of two images under one permutation. -/
theorem all_outcomes (A : Finset (S × T)) (p : X ≃ S) (q : Y ≃ T) (r s : ℕ) :
    Fintype.card ((Fin r × Fin s) × Good A p q) = r*s*A.card := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_congr (bijection A p q),Fintype.card_coe]

theorem shared (A : Finset (S × S)) (p : X ≃ S) (r : ℕ) :
    Fintype.card ((Fin r × Fin r) × Good A p p) = r*r*A.card :=
  all_outcomes A p p r r

theorem diagonal (A : Finset (S × S)) (h : ∀ s, (s,s) ∉ A) (a : X) (p : X ≃ S) :
    (p a,p a) ∉ A := h _
end Retained22
