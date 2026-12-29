import Auxiliary.Terminals
namespace VeryFaulty.Unit.Appendix
open Finset
namespace Core
variable (A : Core)

/-- Retain all terminal pairs initially at the common minimum distance. -/
def Covers (H : Edges A.V) : Prop :=
  H ⊆ A.E ∧ ∀ i j, Walk A.E one (A.X i) (A.Y j) A.L → Walk H one (A.X i) (A.Y j) A.L

theorem prune {k : ℕ} (h : A.Hard 1 k) (b : A.Bip) :
    ∃ B : Core, B.n = A.n ∧ B.d = A.d ∧ B.Exact ∧ k ≤ B.E.card := by
  classical
  have ex : ∃ m, ∃ H, A.Covers H ∧ H.card = m :=
    ⟨_,A.E,⟨Subset.refl _,fun _ _ p => p⟩,rfl⟩
  obtain ⟨H,c,eq⟩ := Nat.find_spec ex
  refine ⟨{ A with E := H },rfl,rfl,⟨?_,?_,h.restrictSep c.1,?_⟩,?_⟩
  · obtain ⟨f,hf⟩ := b
    exact ⟨f,fun _ _ e => hf (c.1 e)⟩
  · exact fun _ _ e r => h.1 (c.1 e) (c.1 r)
  · intro e he
    change e ∈ H at he
    have no : ¬ A.Covers (H.erase e) := by
      intro u
      have := Nat.find_min' ex (show ∃ J, A.Covers J ∧ J.card = (H.erase e).card from
        ⟨_,u,rfl⟩)
      exact (card_erase_lt_of_mem he).not_ge (eq.trans_le this)
    have bad : ¬ ∀ i j, Walk A.E one (A.X i) (A.Y j) A.L →
        Walk (H.erase e) one (A.X i) (A.Y j) A.L :=
      fun p => no ⟨(erase_subset _ _).trans c.1,p⟩
    push Not at bad
    obtain ⟨i,j,p,q⟩ := bad
    exact ⟨i,j,c.2 i j p,q⟩
  · by_contra! small
    obtain ⟨i,j,p,q⟩ := h.2.2 H c.1 small
    exact (Nat.not_succ_le_self A.L) (q A.L (c.2 i j p))

theorem upper : A.E.card ≤ A.n^2 := by
  have h := card_le_univ A.E
  rw [Fintype.card_prod] at h
  rwa [sq]

def empty (n : ℕ) : Core where
  V := Fin n
  I := Fin 0
  X := Fin.elim0
  Y := Fin.elim0
  xi i := Fin.elim0 i
  yi i := Fin.elim0 i
  apart i := Fin.elim0 i
  E := ∅
  L := 0

theorem empty_spec (n : ℕ) :
    (empty n).n = n ∧ (empty n).Exact := by
  refine ⟨Fintype.card_fin n,⟨fun _ => false,fun _ _ h => (notMem_empty _ h).elim⟩,
    fun _ _ h => (notMem_empty _ h).elim,fun i => Fin.elim0 i,
    fun _ h => (notMem_empty _ h).elim⟩

end Core
end VeryFaulty.Unit.Appendix
