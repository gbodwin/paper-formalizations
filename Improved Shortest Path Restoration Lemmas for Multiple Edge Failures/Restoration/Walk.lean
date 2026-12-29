import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Undirected walks. Edge identities are retained across reversals.
The support is a set, but every traversal contributes to the length. -/

namespace Restoration

open Finset

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  w : E → ℝ
  nn : ∀ e, 0 ≤ w e

variable {V E : Type} [DecidableEq E] {G : Graph V E}

def Step (G : Graph V E) (e : E) (x y : V) : Prop :=
  (x = G.src e ∧ y = G.dst e) ∨ (x = G.dst e ∧ y = G.src e)

omit [DecidableEq E] in
theorem Step.rev {e : E} {x y : V} (h : Step G e x y) : Step G e y x :=
  h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)

inductive Walk (G : Graph V E) : V → V → ℝ → Finset E → Prop
  | nil (x : V) : Walk G x x 0 ∅
  | cons {e : E} {x y z : V} {d : ℝ} {S : Finset E} (a : Step G e x y)
      (b : Walk G y z d S) : Walk G x z (G.w e + d) (insert e S)

variable {x y z u v : V} {d r : ℝ} {S T F : Finset E} {e : E}

theorem Step.single (a : Step G e x y) : Walk G x y (G.w e) {e} := by
  simpa using Walk.cons a (Walk.nil y)

theorem Walk.nn (p : Walk G x y d S) : 0 ≤ d := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (G.nn _) ih

theorem Walk.append (p : Walk G x y d S) (q : Walk G y z r T) :
    Walk G x z (d + r) (S ∪ T) := by
  induction p with
  | nil => simpa using q
  | cons a _ ih => simpa [add_assoc] using Walk.cons a (ih q)

theorem Walk.rev (p : Walk G x y d S) : Walk G y x d S := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih => simpa [add_comm] using ih.append a.rev.single

/-- Split immediately before and after a selected traversal. -/
theorem Walk.split (p : Walk G x y d S) (he : e ∈ S) :
    ∃ u v a b A B, Step G e u v ∧ Walk G x u a A ∧ Walk G v y b B ∧
      d = a + G.w e + b ∧ S = A ∪ insert e B := by
  induction p with
  | nil => simp at he
  | @cons f i j k t U h q ih =>
    rcases mem_insert.mp he with rfl | hm
    · exact ⟨i, j, 0, t, ∅, U, h, .nil i, q, by simp, by simp⟩
    obtain ⟨u, v, a, b, A, B, huv, pa, pb, hlen, hsup⟩ := ih hm
    exact ⟨u, v, _, b, _, B, huv, .cons h pa, pb, by rw [hlen]; simp [add_assoc],
      by rw [hsup]; simp [Finset.insert_comm]⟩

/-- Split off the first traversal from a designated fault set. -/
theorem Walk.first (p : Walk G x y d S) (bad : ¬ Disjoint S F) :
    ∃ e ∈ F, ∃ u v a b A B, Step G e u v ∧ Walk G x u a A ∧ Disjoint A F ∧
      Walk G v y b B ∧ d = a + G.w e + b ∧ S = A ∪ insert e B := by
  induction p with
  | nil => simp at bad
  | @cons f i j k t U h q ih =>
    by_cases hf : f ∈ F
    · exact ⟨f, hf, i, j, 0, t, ∅, U, h, .nil i, by simp, q, by simp, by simp⟩
    have hb : ¬ Disjoint U F := fun hU => bad (disjoint_insert_left.mpr ⟨hf, hU⟩)
    obtain ⟨e, he, u, v, a, b, A, B, huv, pa, fa, pb, hlen, hsup⟩ := ih hb
    exact ⟨e, he, u, v, _, b, _, B, huv, .cons h pa,
      disjoint_insert_left.mpr ⟨hf, fa⟩, pb, by rw [hlen]; simp [add_assoc],
      by rw [hsup]; simp [Finset.insert_comm]⟩

/-- Absence of a strict shortcut in the graph with F removed.
Feasibility of the specified path is a separate condition. -/
def Bound (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) : Prop :=
  ∀ ⦃r S⦄, Walk G x y r S → Disjoint S F → d ≤ r

theorem Bound.rev (h : Bound G F x y d) : Bound G F y x d :=
  fun _ _ p hp => h p.rev hp

theorem Bound.mono (h : Bound G F x y d) (sub : F ⊆ T) : Bound G T x y d :=
  fun _ _ p hp => h p (Disjoint.mono_right sub hp)

theorem Bound.subpath {a b : ℝ} (h : Bound G F x y (a + d + b))
    (p : Walk G x u a S) (hp : Disjoint S F)
    (q : Walk G v y b T) (hq : Disjoint T F) : Bound G F u v d := by
  intro r U w hw
  have hr := h ((p.append w).append q) (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hp, hw⟩, hq⟩)
  linarith only [hr]

def UnitWeights (G : Graph V E) : Prop := ∀ e, G.w e = 1

theorem Walk.unitLength (p : Walk G x y d S) (unit : UnitWeights G) :
    ∃ n : ℕ, d = n := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons f _ _ _ _ _ _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, by rw [hn, unit f]; simp [add_comm]⟩

theorem Walk.nonempty_lb (p : Walk G x y d S) (unit : UnitWeights G) (hne : x ≠ y) :
    1 ≤ d := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons e _ _ _ _ _ _ q => rw [unit e]; exact le_add_of_nonneg_right q.nn

end Restoration
