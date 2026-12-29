import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MLWAS
open Finset
noncomputable section
open scoped Classical

abbrev Edges (V : Type) := Finset (Sym2 V)
abbrev Family (V : Type) := Finset (Finset V)

variable {V : Type}

structure Graph (V : Type) where
  E : Edges V
  w : Sym2 V → ℕ
  W : ℕ
  loopless : ∀ x, s(x,x) ∉ E
  bounds : ∀ e ∈ E, 1 ≤ w e ∧ w e ≤ W

inductive Walk (G : Graph V) (H : Edges V) : V → V → ℕ → Prop
  | nil (x) : Walk G H x x 0
  | cons {x y z d} : s(x,y) ∈ H → Walk G H y z d → Walk G H x z (G.w s(x,y) + d)

variable {G : Graph V} {H K F : Edges V} {x y z : V} {d e : ℕ}

theorem Walk.mono (p : Walk G H x y d) (h : H ⊆ K) : Walk G K x y d := by
  induction p with
  | nil => exact .nil _
  | cons hxy _ ih => exact .cons (h hxy) ih

theorem Walk.append (p : Walk G H x y d) (q : Walk G H y z e) : Walk G H x z (d+e) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => rw [Nat.add_assoc]; exact .cons h (ih q)

theorem Walk.edge (h : s(x,y) ∈ H) : Walk G H x y (G.w s(x,y)) := by
  simpa using Walk.cons h (Walk.nil (G := G) y)

theorem Walk.rev (p : Walk G H x y d) : Walk G H y x d := by
  induction p with
  | nil => exact .nil _
  | @cons a b c k h _ ih =>
    rw [Nat.add_comm, Sym2.eq_swap (a := a) (b := b)]
    exact ih.append (.edge (by rwa [Sym2.eq_swap]))

/-- The finite walk comparison handles unreachable pairs vacuously. -/
def Covers (G : Graph V) (H : Edges V) (B : ℕ) (x y : V) : Prop :=
  ∀ d, Walk G G.E x y d → ∃ k, Walk G H x y k ∧ k ≤ d+B

def Spans (G : Graph V) (H : Edges V) (B : ℕ) (S : Finset V) : Prop :=
  H ⊆ G.E ∧ ∀ x ∈ S, ∀ y ∈ S, Covers G H B x y

variable {B : ℕ} {S : Finset V}

theorem Covers.mono (p : Covers G H B x y) (h : H ⊆ K) : Covers G K B x y := by
  intro d q
  obtain ⟨k,r,l⟩ := p d q
  exact ⟨k,r.mono h,l⟩

theorem Covers.rev (p : Covers G H B x y) : Covers G H B y x := by
  intro d q
  obtain ⟨k,r,l⟩ := p d q.rev
  exact ⟨k,r.rev,l⟩

theorem Covers.self : Covers G H B x x := fun _ _ => ⟨0,.nil _,Nat.zero_le _⟩

/-- Exact edge support of a walk, retaining a recursive traversal witness. -/
inductive Trace (G : Graph V) : V → V → ℕ → Edges V → Prop
  | nil (a) : Trace G a a 0 ∅
  | cons {a b c k J} : Trace G b c k J → Trace G a c (G.w s(a,b)+k) (insert s(a,b) J)

theorem Walk.trace (p : Walk G H x y d) : ∃ J ⊆ H, Trace G x y d J := by
  induction p with
  | nil => exact ⟨∅, empty_subset _, .nil _⟩
  | cons h _ ih =>
    obtain ⟨J,hJ,q⟩ := ih
    exact ⟨_, insert_subset h hJ, .cons q⟩

theorem Trace.walk (p : Trace G x y d F) : Walk G F x y d := by
  induction p with
  | nil => exact .nil _
  | cons _ ih => exact .cons (mem_insert_self ..) (ih.mono (subset_insert ..))

def Short (G : Graph V) (x y : V) (d : ℕ) : Prop :=
  ∀ k, Walk G G.E x y k → d ≤ k

theorem shortest (h : ∃ d, Walk G G.E x y d) :
    ∃ d F, F ⊆ G.E ∧ Trace G x y d F ∧ Short G x y d := by
  obtain ⟨J,hJ,q⟩ := (Nat.find_spec h).trace
  exact ⟨Nat.find h,J,hJ,q,fun _ r => Nat.find_min' h r⟩

theorem Short.rev (p : Short G x y d) : Short G y x d :=
  fun _ r => p _ r.rev

def Near (G : Graph V) (H : Edges V) (x : V) (C : Finset V) (k : ℕ) : Prop :=
  ∃ u ∈ C, ∃ i, Walk G H x u i ∧ i ≤ k

def base (G : Graph V) (x : V) (C : Finset V) : ℕ :=
  if h : ∃ i, Near G G.E x C i then Nat.find h else 0

def Diameter (G : Graph V) (H : Edges V) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∃ k, Walk G H a b k ∧ k ≤ 2*G.W

theorem offset {a : V} {C : Finset V}
    (sub : F ⊆ G.E) (diam : Diameter G G.E C)
    (s : Short G x y d) (ha : a ∈ C)
    {i j : ℕ} (p : Walk G F x a i) (q : Walk G F a y j) (eq : i+j=d) :
    base G x C ≤ i ∧ i ≤ base G x C + 2*G.W := by
  have h : Near G G.E x C i := ⟨a,ha,i,p.mono sub,le_rfl⟩
  have h' : ∃ k, Near G G.E x C k := ⟨_,h⟩
  rw [base, dite_eq_left h']
  obtain ⟨b,hb,k,r,hk⟩ := Nat.find_spec h'
  obtain ⟨l,t,hl⟩ := diam b hb a ha
  have := s _ ((r.append t).append (q.mono sub))
  exact ⟨Nat.find_min' h' h,by omega⟩

end
end MLWAS
