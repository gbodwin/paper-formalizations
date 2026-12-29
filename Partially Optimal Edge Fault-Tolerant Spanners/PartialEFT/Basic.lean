import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Edges are unique undirected labels. Their linear order records processing order. -/
namespace PartialEFT
open Finset
variable {V E : Type}

/-- The ground type E consists of the edge labels of a finite simple graph.
Subgraphs on V are given by finite subsets of E. -/
structure Graph (V E : Type) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e
  simple : ∀ e d, (left e = left d ∧ right e = right d) ∨
    (left e = right d ∧ right e = left d) → e = d

namespace Graph
variable {G : Graph V E} {s t u v : V} {p q : List E} {e d : E}

def Link (G : Graph V E) (e : E) (s t : V) : Prop :=
  (G.left e = s ∧ G.right e = t) ∨ (G.left e = t ∧ G.right e = s)

theorem Link.symm (h : G.Link e s t) : G.Link e t s := Or.symm h

theorem Link.unique (h : G.Link e s t) (i : G.Link d s t) : e = d := by
  apply G.simple
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases i with ⟨c,d⟩|⟨c,d⟩ <;> simp [a,b,c,d]

theorem Link.ne (h : G.Link e s t) : s ≠ t := by
  rintro rfl
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact G.loopless _ (a.trans b.symm)

inductive Walk (G : Graph V E) : V → V → List E → Prop
  | nil (s : V) : Walk G s s []
  | cons {s u t : V} {e : E} {p : List E} : G.Link e s u → Walk G u t p → Walk G s t (e :: p)

theorem Link.one (h : G.Link e s t) : G.Walk s t [e] := .cons h (.nil _)

theorem Walk.append (h : G.Walk s t p) (i : G.Walk t u q) : G.Walk s u (p ++ q) := by
  induction h with
  | nil => exact i
  | cons a _ ih => exact .cons a (ih i)

theorem Walk.rev (h : G.Walk s t p) : G.Walk t s p.reverse := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => simpa only [List.reverse_cons] using ih.append a.symm.one

theorem Walk.split (h : G.Walk s t (p ++ q)) : ∃ u, G.Walk s u p ∧ G.Walk u t q := by
  induction p generalizing s with
  | nil => exact ⟨_, .nil _, h⟩
  | cons a p ih =>
    cases h with
    | cons b c =>
      obtain ⟨v,i,j⟩ := ih c
      exact ⟨v, .cons b i, j⟩

theorem Walk.pivot (h : G.Walk s t (p ++ e :: q)) :
    ∃ u v, G.Walk s u p ∧ G.Link e u v ∧ G.Walk v t q := by
  obtain ⟨u,i,j⟩ := h.split
  cases j with
  | cons a b => exact ⟨_,_,i,a,b⟩

/-- A walk is simple when it admits no nonempty return segment. -/
def Simple (G : Graph V E) (s t : V) (p : List E) : Prop :=
  ∀ a b c x, p = a ++ b ++ c → G.Walk s x a → G.Walk x x b → G.Walk x t c → b = []

/-- Delete closed subwalks, retaining only edges of the original walk. -/
theorem Walk.reduce (h : G.Walk s t p) :
    ∃ q, G.Walk s t q ∧ G.Simple s t q ∧ q.Sublist p := by
  induction p using WellFounded.induction (measure List.length).wf with
  | h p ih =>
    
    by_cases hs : G.Simple s t p
    · exact ⟨p,h,hs,List.Sublist.refl _⟩
    unfold Simple at hs
    push Not at hs
    obtain ⟨a,b,c,x,rfl,i,j,l,ne⟩ := hs
    have lt : (a ++ c).length < (a ++ b ++ c).length := by
      simp only [List.length_append]
      have := List.length_pos_of_ne_nil ne
      omega
    obtain ⟨q,w,r,z⟩ := ih (a ++ c) lt (i.append l)
    exact ⟨q,w,r,z.trans ((List.sublist_append_left a b).append_right c)⟩

variable [LinearOrder E]

def Free (B : Finset (E × E)) (p : List E) : Prop :=
  ∀ e ∈ p, ∀ d ∈ p, (e,d) ∉ B

/-- Every pair is written heaviest edge first. A simple detour of length
less than r together with its later closing edge is precisely a short cycle. -/
def Strong (G : Graph V E) (H : Finset E) (B : Finset (E × E)) (r : ℕ) : Prop :=
  (∀ z ∈ B, z.1 ∈ H ∧ z.2 ∈ H ∧ z.2 < z.1) ∧
  ∀ e ∈ H, ∀ s t, G.Link e s t → ∀ p, G.Walk s t p → G.Simple s t p →
    p.length < r → (∀ d ∈ p, d ∈ H ∧ d < e) → ∃ d ∈ p, (e,d) ∈ B

theorem Strong.detour {H : Finset E} {B : Finset (E × E)} {r : ℕ}
    (h : G.Strong H B r) (he : e ∈ H) (l : G.Link e s t) (w : G.Walk s t p)
    (len : p.length < r) (hp : ∀ d ∈ p, d ∈ H ∧ d < e) : ∃ d ∈ p, (e,d) ∈ B := by
  obtain ⟨q,w',hs,i⟩ := w.reduce
  obtain ⟨d,hd,b⟩ := h.2 e he s t l q w' hs (lt_of_le_of_lt i.length_le len)
    (fun d hd => hp d (i.subset hd))
  exact ⟨d,i.subset hd,b⟩

/-- Comparison at the first of any adjacent pair is up at odd positions. -/
def Alt (p : List E) : Prop :=
  ∀ (a : List E) e d b, p = a ++ e :: d :: b →
    (a.length % 2 = 0 → e < d) ∧ (a.length % 2 = 1 → d < e)

structure Good (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (s t : V) (p : List E) : Prop where
  walk : G.Walk s t p
  edges : ∀ e ∈ p, e ∈ H
  trail : p.Nodup
  free : Free B p
  alt : Alt p

end Graph
end PartialEFT
