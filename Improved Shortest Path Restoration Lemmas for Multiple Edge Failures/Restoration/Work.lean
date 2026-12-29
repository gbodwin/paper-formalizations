import Restoration.Relax
import Restoration.Runtime
import Mathlib.Data.Fintype.Prod

/-! Work of the finite procedures on pp. 15–17. Vertices and edges index
registers. A unit is a bounded-arity operation on indices, bits or real
labels (including one undirected edge relaxation). Input lists, output
sets and matrices are scanned by position. Charge both matchings and
the full update rectangle on every round, including the terminal one. -/

namespace Restoration.Work
open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E} {F D A : Finset E}
  {N M : E → Finset E}

/-- Restrict the external algorithm to the supplied finite rows, even if
the abstract implementation could examine values away from its input. -/
def restrictRows (D : Finset E) (N : E → Finset E) (e : E) : Finset E :=
  if e ∈ D then N e else ∅

theorem restrict_eq (D : Finset E) (N : E → Finset E) :
    ∀ e ∈ D, restrictRows D N e = N e := by
  intro e h
  simp [restrictRows,h]

def active (s : Matcher E) : Matcher E where
  query D N := s.query D (restrictRows D N)
  yes := fun {D N} h => (s.yes h).congr Subset.rfl (restrict_eq D N)
  no := by
    intro D N A h
    obtain ⟨sub,lt⟩ := s.no h
    refine ⟨sub,?_⟩
    rw [biUnion_congr (rfl : A = A) (fun e he => restrict_eq D N e (sub he))] at lt
    exact lt

/-- Fixed-loop implementation of the update. One bit per candidate
column, scanning every potential row, even outside the deficient set. -/
def update (F D A : Finset E) (N : E → Finset E) : Finset E :=
  F.filter fun b => (b ∈ D ∧ b ∉ A) ∨ ∃ e ∈ F, e ∈ A ∧ b ∈ N e

theorem update_eq (d : D ⊆ F) (a : A ⊆ D) (rows : ∀ e, N e ⊆ F) :
    update F D A N = swapSet D A N := by
  ext b
  rw [update,mem_filter,swapSet,mem_union,mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨_,h|⟨e,_,ha,hb⟩⟩
    · exact .inl h
    · exact .inr ⟨e,ha,hb⟩
  · rintro (h|⟨e,ha,hb⟩)
    · exact ⟨d h.1,.inl h⟩
    · exact ⟨rows e hb,.inr ⟨e,d (a ha),ha,hb⟩⟩

omit [DecidableEq E] in
theorem update_work (F : Finset E) :
    (∑ _b ∈ F, (1 + ∑ _e ∈ F, 1 : ℕ)) = F.card * (F.card+1) := by
  simp [Nat.add_comm]

/-- The only cited runtime. The p.16 primal-dual matching procedure
[CLRS09] supplies a uniform polynomial bound on a graph with at most
f rows and f columns. Charge that full bound to every invocation. -/
structure Matching where
  coeff : ℕ
  degree : ℕ

def Matching.budget (B : Matching) (f : ℕ) := B.coeff * (2*f+1)^B.degree

/-- Admissible external implementation, with its actual matching time.
No graph-specific work is part of its contract. -/
structure Cited (E : Type) [DecidableEq E] (B : Matching) where
  solver : Matcher E
  time : Finset E → (E → Finset E) → ℕ
  bound : ∀ (F D : Finset E) (N : E → Finset E), D ⊆ F → (∀ e ∈ D, N e ⊆ F) →
    time D (restrictRows D N) ≤ B.budget F.card

variable {B : Matching} (C : Cited E B)

def roundWork (C : Cited E B) (F D : Finset E) (L R : E → Finset E) :=
  C.time D (restrictRows D L) + C.time D (restrictRows D R) +
    ∑ _b ∈ F, (1 + ∑ _e ∈ F, 1 : ℕ)

def loop (C : Cited E B) (F : Finset E) (L R : E → Finset E)
    (D : Finset E) : ℕ → Finset E × ℕ
  | 0 => (D,0)
  | n+1 =>
    let w := roundWork C F D L R
    match C.solver.query D (restrictRows D L), C.solver.query D (restrictRows D R) with
    | some A, _ =>
      let z := loop C F L R (update F D A L) n
      (z.1,z.2+w)
    | none, some A =>
      let z := loop C F L R (update F D A R) n
      (z.1,z.2+w)
    | none, none => (D,w)

theorem loop_spec (L R : E → Finset E) (hl : ∀ e, L e ⊆ F) (hr : ∀ e, R e ⊆ F)
    (hd : D ⊆ F) (n : ℕ) :
    let z := loop C F L R D n
    let old := reduceLoop (active C.solver) L R D n
    z.1 = old.1 ∧ z.2 ≤ old.2 * (2 * B.budget F.card + F.card*(F.card+1)) := by
  induction n generalizing D with
  | zero => exact ⟨rfl,by simp [loop,reduceLoop]⟩
  | succ n ih =>
    have price : roundWork C F D L R ≤ 2 * B.budget F.card + F.card*(F.card+1) := by
      unfold roundWork
      rw [update_work,two_mul]
      exact Nat.add_le_add (Nat.add_le_add (C.bound F D L hd fun e _ => hl e)
        (C.bound F D R hd fun e _ => hr e)) le_rfl
    simp only [loop,reduceLoop,roundStep,active]
    cases hL : C.solver.query D (restrictRows D L) with
    | some A =>
      obtain ⟨ha,_⟩ := C.solver.no hL
      dsimp only
      rw [update_eq hd ha hl]
      obtain ⟨eq,le⟩ := ih (swapSet_sub hd hl (A := A))
      exact ⟨eq,by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add le price⟩
    | none =>
      cases hR : C.solver.query D (restrictRows D R) with
      | some A =>
        obtain ⟨ha,_⟩ := C.solver.no hR
        dsimp only
        rw [update_eq hd ha hr]
        obtain ⟨eq,le⟩ := ih (swapSet_sub hd hr (A := A))
        exact ⟨eq,by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add le price⟩
      | none => dsimp only; exact ⟨rfl,by simpa only [one_mul] using price⟩

end
end Restoration.Work

