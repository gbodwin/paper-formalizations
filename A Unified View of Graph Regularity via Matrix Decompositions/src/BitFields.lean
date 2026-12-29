import BitBound
import OccStep
namespace GraphRegularity.Occ.Stack
open Tr GraphRegularity.RefineRun
variable {n : ℕ}

def prior (P : Part (Fin n)) : List (Attr (Fin n)) :=
  ((List.finRange P.k).map fun a j => decide (P.f j = a)).reverse

def weakFields (C : Cut (Fin n)) := [C.1,C.2]

def pairsList (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange (k*k)).map finProdFinEquiv.symm

def strongFields {k : ℕ} (C : Fin k × Fin k → Cut (Fin n)) :=
  (pairsList k).flatMap fun i => weakFields (C i)

theorem priorLength (P : Part (Fin n)) : (prior P).length = P.k := by simp [prior]

theorem priorCode (P : Part (Fin n)) : encodePart P = packed (prior P) (List.finRange n) := by
  simp [encodePart,packed,prior,code,Function.comp_def]

theorem priorEq (P : Part (Fin n)) (i j : Fin n) :
    (∀ f ∈ prior P, f i = f j) ↔ P.f i = P.f j := by
  simp only [prior,List.mem_reverse,List.forall_mem_map,List.mem_finRange,forall_const]
  constructor
  · intro h
    have e := h (P.f j)
    simpa using e
  · intro h a
    rw [h]

theorem pairsMem {k : ℕ} (a : Fin k × Fin k) : a ∈ pairsList k := by
  exact List.mem_map.mpr ⟨finProdFinEquiv a,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩

theorem strongAll {k : ℕ} (C : Fin k × Fin k → Cut (Fin n)) (i j : Fin n) :
    (∀ f ∈ strongFields C, f i = f j) ↔
    ∀ a, (C a).1 i = (C a).1 j ∧ (C a).2 i = (C a).2 j := by
  simp [strongFields,weakFields,pairsMem]
  constructor
  · intro h a b
    exact ⟨h _ a b (.inl rfl), h _ a b (.inr rfl)⟩
  · intro h f a b e
    rcases e with rfl|rfl
    · exact (h a b).1
    · exact (h a b).2

theorem strongLength {k : ℕ} (C : Fin k × Fin k → Cut (Fin n)) :
    (strongFields C).length = 2*k*k := by
  suffices ∀ l : List (Fin k × Fin k), (l.flatMap fun i => weakFields (C i)).length = 2*l.length by
    simpa [strongFields,pairsList,mul_assoc] using this (pairsList k)
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [weakFields]; omega

theorem weakTags (P : Part (Fin n)) (C : Cut (Fin n)) (p : Fin n × Fin n) :
    (weakMatch P.f C p).1 = true ↔
      signature (prior P ++ weakFields C) p.1 = signature (prior P ++ weakFields C) p.2 := by
  rw [signature,signature,List.map_inj_left,List.forall_mem_append,priorEq]
  simp [weakFields,weakMatch,both,binary,old_eq]

theorem strongTags (P : Part (Fin n)) (C : Fin P.k × Fin P.k → Cut (Fin n))
    (p : Fin n × Fin n) :
    (strongMatch P.f C p).1 = true ↔
      signature (prior P ++ strongFields C) p.1 = signature (prior P ++ strongFields C) p.2 := by
  rw [signature,signature,List.map_inj_left,List.forall_mem_append,priorEq,strongAll]
  simp [strongMatch,unary,binary,old_eq,misses_eq]
end GraphRegularity.Occ.Stack
