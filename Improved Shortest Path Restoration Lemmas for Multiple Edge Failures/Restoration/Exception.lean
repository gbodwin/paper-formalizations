import Restoration.Consequences
import Mathlib.Data.Fintype.Card

/-! Page 3. A single edge can require the entire deletion budget.
The graph has f disjoint two-edge detours of weight two in parallel
with one direct edge of weight three. -/

namespace Restoration.Exception

open Finset
noncomputable section

abbrev Vertex (f : ℕ) := Option (Option (Fin f))
abbrev Edge (f : ℕ) := Option (Fin f × Bool)

def graph (f : ℕ) : Graph (Vertex f) (Edge f) where
  src
    | none => none
    | some (_, false) => none
    | some (i, true) => some (some i)
  dst
    | none => some none
    | some (i, false) => some (some i)
    | some (_, true) => some none
  w
    | none => 3
    | some _ => 1
  nn := by
    rintro (_ | _)
    · change (0 : ℝ) ≤ 3
      linarith
    · exact zero_le_one

def direct (f : ℕ) : Path (graph f) where
  n := 1
  atV i := if i = 0 then none else some none
  coord i := if i = 0 then 0 else 3
  link _ := {none}
  step := by
    intro i hi
    have h : i = 0 := by omega
    subst i
    exact ⟨none, rfl, .inl ⟨rfl, rfl⟩, by simp [graph]⟩

def faults (f : ℕ) : Finset (Edge f) :=
  univ.image (fun i : Fin f => some (i, false))

theorem delete_left (f : ℕ) : (direct f).Replacement f 0 1 := by
  refine ⟨faults f, ?_, ?_, ?_⟩
  · exact card_image_le.trans (by simp)
  · intro i _ _
    simp [direct, faults]
  · intro r S w clean
    change Walk (graph f) none (some none) r S at w
    change (3 : ℝ) - 0 ≤ r
    rw [sub_zero]
    cases w with
    | @cons e _ _ _ _ _ step q =>
      have free := (disjoint_insert_left.mp clean).1
      cases e with
      | none =>
        change (3 : ℝ) ≤ 3 + _
        exact le_add_of_nonneg_right q.nn
      | some t =>
        obtain ⟨i, a⟩ := t
        cases a
        · exact (free (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).elim
        · simp [Step, graph] at step

theorem lower (f : ℕ) (D : Finset (Edge f)) (h : (direct f).Valid D 0 1) :
    f ≤ D.card := by
  have hit : ∀ i : Fin f, some (i,false) ∈ D ∨ some (i,true) ∈ D := by
    intro i
    by_contra! avoid
    have a : Step (graph f) (some (i,false)) none (some (some i)) := .inl ⟨rfl, rfl⟩
    have b : Step (graph f) (some (i,true)) (some (some i)) (some none) := .inl ⟨rfl, rfl⟩
    have lt := h.2 (a.single.append b.single) (by
      rw [disjoint_union_left]
      exact ⟨disjoint_singleton_left.mpr avoid.1, disjoint_singleton_left.mpr avoid.2⟩)
    change (3 : ℝ) - 0 ≤ 1 + 1 at lt
    linarith only [lt]
  let pick (i : Fin f) : Edge f := some (i, decide (some (i,false) ∉ D))
  have inj : Function.Injective pick := by
    intro i j eq
    exact (Prod.mk.inj (Option.some.inj eq)).1
  have sub : univ.image pick ⊆ D := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_cases hi : some (i,false) ∈ D
    · simp [pick, hi]
    · simpa [pick, hi] using (hit i).resolve_left hi
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem exceptional_edge (f : ℕ) (positive : 0 < f) :
    (direct f).n = 1 ∧ (direct f).Replacement f 0 1 ∧
      ¬ (direct f).Replacement (f-1) 0 1 := by
  refine ⟨rfl, delete_left f, ?_⟩
  rintro ⟨D, card, valid⟩
  have := lower f D valid
  omega

end
end Restoration.Exception
