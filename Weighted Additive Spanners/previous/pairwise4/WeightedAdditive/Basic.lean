import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

open Finset
open scoped Classical
noncomputable section
namespace WA

abbrev Ed (V : Type) := Finset (Sym2 V)

structure Graph (V : Type) where
  E : Ed V
  w : Sym2 V → ℝ
  W : ℝ
  nonneg : 0 ≤ W
  pos : ∀ e ∈ E, 0 < w e
  bound : ∀ e ∈ E, w e ≤ W

variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j : ℕ}

def miss (F : Ed V) (e : Sym2 V) : ℕ := if e ∈ F then 0 else 1

/-- Walk in G with cost, number of traversals outside F, exact edge and vertex sets. -/
inductive Path (G : Graph V) (F : Ed V) :
    V → V → ℝ → ℕ → Ed V → Finset V → Prop where
  | nil (x : V) : Path G F x x 0 0 ∅ {x}
  | step {x y z : V} {a : ℝ} {i : ℕ} {A : Ed V} {Z : Finset V}
      (e : s(x,y) ∈ G.E) (p : Path G F y z a i A Z) :
      Path G F x z (G.w s(x,y) + a) (miss F s(x,y) + i) (insert s(x,y) A) (insert x Z)

def Can (G : Graph V) (F : Ed V) (x y : V) (c : ℝ) :=
  ∃ a ≤ c, ∃ A Z, Path G F x y a 0 A Z

def Connected (G : Graph V) := ∀ x y, ∃ c, Can G G.E x y c

theorem Path.nn (p : Path G F x y a i A Z) : 0 ≤ a := by
  induction p with
  | nil => exact le_rfl
  | step e _ ih => exact add_nonneg (G.pos _ e).le ih

theorem Path.sub (p : Path G F x y a i A Z) : A ⊆ G.E := by
  induction p with
  | nil => exact empty_subset _
  | step e _ ih => exact insert_subset e ih

theorem Path.ends (p : Path G F x y a i A Z) : x ∈ Z ∧ y ∈ Z := by
  induction p with
  | nil => simp
  | step _ _ ih => exact ⟨mem_insert_self .., mem_insert_of_mem ih.2⟩

theorem Path.cost (p : Path G F x y a i A Z) : #(A \ F) ≤ i := by
  induction p with
  | nil => simp
  | @step u v _ _ _ D _ e _ ih =>
    by_cases h : s(u,v) ∈ F
    · simpa [miss,h,insert_sdiff_of_mem] using ih
    · simp only [insert_sdiff_of_notMem _ h, miss, h, ↓reduceIte, Nat.one_add]
      exact (card_insert_le ..).trans (Nat.succ_le_succ ih)

theorem Path.single (h : s(x,y) ∈ G.E) :
    Path G F x y (G.w s(x,y)) (miss F s(x,y)) {s(x,y)} {x,y} := by
  simpa using Path.step h (Path.nil (F := F) y)

theorem Path.append (p : Path G F x y a i A Z) (q : Path G F y z b j B Y) :
    Path G F x z (a+b) (i+j) (A ∪ B) (Z ∪ Y) := by
  induction p with
  | nil => simpa [q.ends.1] using q
  | step h _ ih => simpa [add_assoc] using Path.step h (ih q)

theorem Path.rev (p : Path G F x y a i A Z) : Path G F y x a i A Z := by
  induction p with
  | nil => exact .nil _
  | @step u v _ _ _ D T e p ih =>
    have h := ih.append (Path.single (x := v) (y := u) (by rw [Sym2.eq_swap]; exact e))
    rw [Sym2.eq_swap (a := v) (b := u), add_comm, Nat.add_comm, union_comm,
        union_comm T, singleton_union, insert_union, singleton_union, insert_eq_of_mem (mem_insert_of_mem p.ends.1)] at h
    exact h

theorem Path.change (p : Path G F x y a i A Z) (H : Ed V) :
    ∃ j, Path G H x y a j A Z := by
  induction p with
  | nil => exact ⟨_, .nil _⟩
  | step h _ ih => obtain ⟨_,q⟩ := ih; exact ⟨_, .step h q⟩

theorem Path.use (p : Path G F x y a i A Z) (h : A ⊆ H) : Can G H x y a := by
  obtain ⟨m,q⟩ := p.change H
  have hm : m = 0 := by
    clear p
    induction q with
    | nil => rfl
    | step _ _ ih =>
      obtain ⟨hu,hv⟩ := insert_subset_iff.mp h
      simp [miss,hu,ih hv]
  exact ⟨a,le_rfl,_,_,hm ▸ q⟩

theorem Can.mono (p : Can G F x y a) (h : F ⊆ H) : Can G H x y a := by
  obtain ⟨_,hl,_,_,q⟩ := p
  have he := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero q.cost))
  obtain ⟨_,hr,q'⟩ := q.use (he.trans h)
  exact ⟨_,hr.trans hl,q'⟩

theorem Can.weaken (p : Can G F x y a) (h : a ≤ b) : Can G F x y b := by
  obtain ⟨_,hl,q⟩ := p
  exact ⟨_,hl.trans h,q⟩

theorem Can.rev (p : Can G F x y a) : Can G F y x a := by
  obtain ⟨_,hl,_,_,q⟩ := p
  exact ⟨_,hl,_,_,q.rev⟩

theorem Can.add (p : Can G F x y a) (q : Can G F y z b) : Can G F x z (a+b) := by
  obtain ⟨_,hl,_,_,p'⟩ := p
  obtain ⟨_,hr,_,_,q'⟩ := q
  exact ⟨_,add_le_add hl hr,_,_,p'.append q'⟩

theorem Can.edge (h : s(x,y) ∈ G.E) (e : s(x,y) ∈ F) : Can G F x y (G.w s(x,y)) :=
  (Path.single (F := F) h).use (singleton_subset_iff.mpr e)

theorem Can.refl (G : Graph V) (F : Ed V) (x : V) : Can G F x x 0 :=
  ⟨_,le_rfl,_,_,.nil x⟩

end WA
