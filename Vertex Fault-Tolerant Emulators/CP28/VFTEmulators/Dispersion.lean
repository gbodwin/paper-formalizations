import VFTEmulators.Survivors
namespace VFTEmulators
open Finset
noncomputable section
variable {I : Type*} {rank : I → ℕ} {accept : List I → Prop} {p q : List I}

/-- A node of the recursive split tree. Lists store edges in reverse order. -/
inductive Piece (rank : I → ℕ) (p : List I) : List I → Prop
  | root : Piece rank p p
  | left {l r : List I} {e : I} : Piece rank p (l ++ e :: r) →
      (∀ a ∈ l ++ e :: r, rank a ≤ rank e) → Piece rank p l
  | right {l r : List I} {e : I} : Piece rank p (l ++ e :: r) →
      (∀ a ∈ l ++ e :: r, rank a ≤ rank e) → Piece rank p r

theorem Piece.infix (h : Piece rank p q) : q <:+: p := by
  induction h with
  | root => exact List.infix_refl _
  | left _ _ ih => exact (List.prefix_append ..).isInfix.trans ih
  | @right l r e _ _ ih =>
    have h : r <:+: l ++ e :: r := ⟨l ++ [e],[],by simp⟩
    exact h.trans ih

/-- The tie-broken decision for a splittable path is parameterized by accept. -/
inductive Dispersed (rank : I → ℕ) (accept : List I → Prop) : List I → Prop
  | nil : Dispersed rank accept []
  | branch {l r : List I} {e : I} : (∀ a ∈ l ++ e :: r, rank a ≤ rank e) →
      Dispersed rank accept l → Dispersed rank accept r → accept (l ++ e :: r) →
      Dispersed rank accept (l ++ e :: r)

theorem dispersed_of_no_bad [DecidableEq I]
    (all : ∀ l e r, Piece rank p (l ++ e :: r) →
      (∀ a ∈ l ++ e :: r, rank a ≤ rank e) → Dispersed rank accept l →
      Dispersed rank accept r → accept (l ++ e :: r)) :
    Dispersed rank accept p := by
  suffices aux : ∀ n, ∀ t : List I, t.length = n → Piece rank p t → Dispersed rank accept t from
    aux _ p rfl .root
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t len pc
    by_cases h : t = []
    · rw [h]; exact .nil
    have ne : t.toFinset.Nonempty := by
      cases t with
      | nil => contradiction
      | cons a t => exact ⟨a,by simp⟩
    obtain ⟨e,he,top⟩ := t.toFinset.exists_max_image rank ne
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp he)
    have big := fun a (ha : a ∈ l ++ e :: r) => top a (List.mem_toFinset.mpr ha)
    simp only [List.length_append,List.length_cons] at len
    have left := ih l.length (by omega) l rfl (.left pc big)
    have right := ih r.length (by omega) r rfl (.right pc big)
    exact .branch big left right (all l e r pc big left right)

variable {B V : Type*} [DecidableEq V] [DecidableEq B]
  {k d f : ℕ} {G : Graph B} {π : B → V} {F : Sym2 B → Finset V}
  {P : Sym2 B → Fin k → Finset (Finset V)} {ρ : Sym2 B → ℕ}
  {takePath : List (Sym2 B) → Prop}

/-- Vertices of G are buckets. Thus consecutive edges must meet in the same bucket.
Vertex simplicity is measured on the parent vertices, before splitting. -/
def SALA (G : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (k : ℕ) (p : List (Sym2 B)) :=
  (∃ e x, Alternates G ρ k e x p) ∧ (support π p).card = k+1 ∧
    ∀ e ∈ p, Disjoint (support π p) (F e)

def SALAD (G : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (k : ℕ) (takePath : List (Sym2 B) → Prop) (p : List (Sym2 B)) :=
  SALA G π ρ F k p ∧ Dispersed ρ takePath p

def Covers (G : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (P : Sym2 B → Fin k → Finset (Finset V)) (takePath : List (Sym2 B) → Prop) :=
  ∀ p, SALA G π ρ F k p → ∀ l e r, Piece ρ p (l ++ e :: r) →
    (∀ a ∈ l ++ e :: r, ρ a ≤ ρ e) → Dispersed ρ takePath l →
    Dispersed ρ takePath r → ¬takePath (l ++ e :: r) →
    ∀ j : Fin k, j.val = l.length+r.length → support π (l ++ e :: r) ∈ P e j

variable [Fintype V] {w : V → Fin d} {c : Fin d}

theorem surviving_dispersed {t : List (Sym2 B)}
    (cv : Covers G π ρ F P takePath) (a : SALA G π ρ F k t)
    (inside : ∀ e ∈ t, e ∈ split G π c F P w) : Dispersed ρ takePath t := by
  apply dispersed_of_no_bad
  intro l e r pc top left right
  by_contra reject
  obtain ⟨z,x,path⟩ := a.1
  have len := pc.infix.length_le.trans (alternating_info path).1.le
  simp only [List.length_append,List.length_cons] at len
  let i : Fin k := ⟨l.length+r.length,by omega⟩
  have m := cv t a l e r pc top left right reject i rfl
  have sub := fun a (ha : a ∈ l ++ e :: r) => inside a (pc.infix.subset ha)
  have ok := (mem_sdiff.mp (mem_filter.mp (sub e (by simp))).2).2
  exact ok (mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,
    mem_biUnion.mpr ⟨_,m,surviving_support sub⟩⟩)))

end
end VFTEmulators
