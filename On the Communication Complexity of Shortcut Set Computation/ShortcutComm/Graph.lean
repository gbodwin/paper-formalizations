import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card

/-! Directed relations, exact hop counts and the shortcut predicate of Definition 1. -/

namespace ShortcutComm

abbrev Graph (V : Type) := V → V → Prop
abbrev Input (n : ℕ) := Graph (Fin n)

variable {V : Type} {G T H : Graph V} {x y z : V} {d k j : ℕ}

def rev (G : Graph V) : Graph V := fun x y => G y x

@[simp] theorem rev_rev (G : Graph V) : rev (rev G) = G := rfl

theorem rev_mono (h : T ≤ G) : rev T ≤ rev G := fun u v => h v u

theorem rev_sup (G H : Graph V) : rev (G ⊔ H) = rev G ⊔ rev H := rfl

inductive Walk (G : Graph V) : V → V → ℕ → Prop where
  | nil (x : V) : Walk G x x 0
  | cons {x y z : V} {k : ℕ} (e : G x y) (tail : Walk G y z k) : Walk G x z (k+1)

/-- Reflexive closure includes a zero-hop walk, even for isolated vertices. -/
def Reach (G : Graph V) : Graph V := fun u v => ∃ k, Walk G u v k

def Within (G : Graph V) (d : ℕ) : Graph V := fun u v => ∃ k ≤ d, Walk G u v k

def DAG (G : Graph V) : Prop := ∀ ⦃u v⦄, G u v → ¬ Reach G v u

def Valid (G H : Graph V) (d : ℕ) : Prop :=
  H ≤ Reach G ∧ Reach G ≤ Within (G ⊔ H) d

open Classical in
noncomputable def edgeCount [Fintype V] (G : Graph V) : ℕ :=
  (Finset.univ.filter fun e : V × V => G e.1 e.2).card

theorem edgeCount_le [Fintype V] (G : Graph V) :
    edgeCount G ≤ Fintype.card V * Fintype.card V := by
  rw [← Fintype.card_prod]
  exact Finset.card_le_univ _

namespace Walk

theorem single (e : G x y) : Walk G x y 1 := .cons e (.nil _)

theorem reach (w : Walk G x y k) : Reach G x y := ⟨k, w⟩

theorem within (w : Walk G x y k) (hk : k ≤ d) : Within G d x y := ⟨k, hk, w⟩

theorem mono (h : T ≤ G) (w : Walk T x y k) : Walk G x y k := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (h _ _ e) ih

theorem append (w : Walk G x y k) (w' : Walk G y z j) : Walk G x z (k+j) := by
  induction w with
  | nil => simpa only [Nat.zero_add] using w'
  | cons e _ ih =>
    rw [Nat.succ_add]
    exact .cons e (ih w')

theorem snoc (w : Walk G x y k) (e : G y z) : Walk G x z (k+1) :=
  w.append (.single e)

theorem reverse (w : Walk G x y k) : Walk (rev G) y x k := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact ih.snoc e

theorem zero_eq (w : Walk G x y 0) : x = y := by cases w; rfl

theorem last (w : Walk G x y (k+1)) : ∃ z, Walk G x z k ∧ G z y := by
  have wr := w.reverse
  cases wr with
  | cons e tail => exact ⟨_, tail.reverse, e⟩

end Walk

namespace Reach

@[refl] theorem refl (x : V) : Reach G x x := ⟨0, .nil x⟩

theorem edge (e : G x y) : Reach G x y := (Walk.single e).reach

theorem trans (a : Reach G x y) (b : Reach G y z) : Reach G x z := by
  obtain ⟨_, w⟩ := a
  obtain ⟨_, v⟩ := b
  exact (w.append v).reach

theorem mono (h : T ≤ G) (a : Reach T x y) : Reach G x y := by
  obtain ⟨_, w⟩ := a
  exact (w.mono h).reach

theorem reverse (a : Reach G x y) : Reach (rev G) y x := by
  obtain ⟨_, w⟩ := a
  exact w.reverse.reach

theorem lift (h : T ≤ Reach G) (a : Reach T x y) : Reach G x y := by
  obtain ⟨_, w⟩ := a
  induction w with
  | nil => exact .refl _
  | cons e _ ih => exact (h _ _ e).trans ih

theorem lift_union (h : H ≤ Reach G) : Reach (G ⊔ H) = Reach G := by
  apply le_antisymm
  · exact fun _ _ a => a.lift (sup_le (fun _ _ e => edge e) h)
  · exact fun _ _ a => a.mono le_sup_left

end Reach

namespace Within

theorem reach (w : Within G d x y) : Reach G x y := by
  obtain ⟨_, _, h⟩ := w
  exact h.reach

theorem mono (h : T ≤ G) (w : Within T d x y) : Within G d x y := by
  obtain ⟨k, hk, wk⟩ := w
  exact ⟨k, hk, wk.mono h⟩

theorem weaken (h : k ≤ d) (w : Within G k x y) : Within G d x y := by
  obtain ⟨i, hi, wi⟩ := w
  exact ⟨i, le_trans hi h, wi⟩

theorem append (w : Within G k x y) (w' : Within G j y z) : Within G (k+j) x z := by
  obtain ⟨i, hi, wi⟩ := w
  obtain ⟨l, hl, wl⟩ := w'
  exact ⟨_, Nat.add_le_add hi hl, wi.append wl⟩

end Within

/-- Reachability can never change when only valid shortcuts are added. -/
theorem Valid.reach_eq (h : Valid G H d) : Reach (G ⊔ H) = Reach G :=
  Reach.lift_union h.1

theorem valid_closure (G : Graph V) (hd : 1 ≤ d) : Valid G (Reach G) d :=
  ⟨le_rfl, fun _ _ h => (Walk.single (G := G ⊔ Reach G) (Or.inr h)).within hd⟩

theorem DAG.mono (hG : DAG G) (h : T ≤ G) : DAG T :=
  fun _ _ e r => hG (h _ _ e) (r.mono h)

end ShortcutComm
