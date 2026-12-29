import Restoration.Distance
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite nonnegative instances have exact distance tables, with an
explicit unreachable value. This is an existence proof, independent
of the polynomial shortest-path algorithm used to fill the tables. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E}

inductive Trail (G : Graph V E) : V → V → ℝ → Finset E → Prop
  | nil (x : V) : Trail G x x 0 ∅
  | cons {e : E} {x y z : V} {d : ℝ} {S : Finset E} (a : Step G e x y)
      (b : Trail G y z d S) (fresh : e ∉ S) : Trail G x z (G.w e + d) (insert e S)

variable {x y z u v : V} {d : ℝ} {S F : Finset E} {e : E}

theorem Trail.walk (t : Trail G x y d S) : Walk G x y d S := by
  induction t with
  | nil => exact .nil _
  | cons h _ _ ih => exact .cons h ih

theorem Trail.sum (t : Trail G x y d S) : d = ∑ a ∈ S, G.w a := by
  induction t with
  | nil => simp
  | cons _ _ fresh ih => rw [sum_insert fresh, ih]

/-- Removing a prefix through a specified edge leaves a shorter or
equal trail which does not use that edge again. -/
theorem Trail.suffix (t : Trail G x y d S) (he : e ∈ S) :
    ∃ u v c T, Step G e u v ∧ Trail G v y c T ∧ e ∉ T ∧ T ⊆ S ∧ c ≤ d := by
  induction t with
  | nil => simp at he
  | @cons f i j k r U h q fresh ih =>
    rcases mem_insert.mp he with eq | mem
    · subst e
      exact ⟨i, j, r, U, h, q, fresh, subset_insert _ _, le_add_of_nonneg_left (G.nn f)⟩
    obtain ⟨u, v, c, T, a, b, g, sub, le⟩ := ih mem
    exact ⟨u, v, c, T, a, b, g, Subset.trans sub (subset_insert _ _),
      le.trans (le_add_of_nonneg_left (G.nn f))⟩

omit [DecidableEq E] in
theorem Step.ends (s : Step G e x y) (h : Step G e u v) : x = u ∨ x = v := by
  rcases s with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases h with ⟨b, c⟩ | ⟨b, c⟩
  · exact .inl (a.trans b.symm)
  · exact .inr (a.trans c.symm)
  · exact .inr (a.trans c.symm)
  · exact .inl (a.trans b.symm)

theorem Walk.trim (w : Walk G x y d S) :
    ∃ c T, Trail G x y c T ∧ T ⊆ S ∧ c ≤ d := by
  induction w with
  | nil => exact ⟨0, ∅, .nil _, Subset.rfl, le_rfl⟩
  | @cons e i j k r U h _ ih =>
    obtain ⟨c, T, t, sub, le⟩ := ih
    by_cases hit : e ∈ T
    · obtain ⟨u, v, a, A, s, z, fresh, incl, small⟩ := t.suffix hit
      rcases h.ends s with eq | eq
      · subst i
        exact ⟨_, _, .cons s z fresh, insert_subset_insert e (Subset.trans incl sub),
          add_le_add le_rfl (small.trans le)⟩
      · subst i
        exact ⟨_, _, z, Subset.trans (Subset.trans incl sub) (subset_insert _ _),
          (small.trans le).trans (le_add_of_nonneg_left (G.nn _))⟩
    · exact ⟨_, _, .cons h t hit, insert_subset_insert e sub, add_le_add le_rfl le⟩

variable [Fintype E]

theorem distance_entry (G : Graph V E) (F : Finset E) (x y : V) :
    ∃ d : Option ℝ, (∀ r, d = some r → ∃ S, Walk G x y r S ∧ Disjoint S F) ∧
      ∀ r S, Walk G x y r S → Disjoint S F → ∃ a, d = some a ∧ a ≤ r := by
  classical
  let cost := fun S : Finset E => ∑ e ∈ S, G.w e
  let A := (univ : Finset E).powerset.filter fun S =>
    Walk G x y (cost S) S ∧ Disjoint S F
  have reduces : ∀ r S, Walk G x y r S → Disjoint S F → ∃ T ∈ A, cost T ≤ r := by
    intro r S w free
    obtain ⟨c, T, t, sub, le⟩ := w.trim
    have eq : c = cost T := t.sum
    exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), eq ▸ t.walk,
      Disjoint.mono_left sub free⟩, eq ▸ le⟩
  by_cases hn : A.Nonempty
  · obtain ⟨S, hs, best⟩ := exists_min_image A cost hn
    refine ⟨some (cost S), ?_, ?_⟩
    · intro r hr
      cases hr
      exact ⟨S, (mem_filter.mp hs).2⟩
    · intro r T w free
      obtain ⟨U, hu, le⟩ := reduces r T w free
      exact ⟨_, rfl, (best U hu).trans le⟩
  · refine ⟨none, by simp, ?_⟩
    intro r T w free
    obtain ⟨U, hu, _⟩ := reduces r T w free
    exact (hn ⟨U, hu⟩).elim

theorem distances_exist (G : Graph V E) (F : Finset E) : Nonempty (Distances G F) := by
  choose q h using distance_entry G F
  exact ⟨⟨q, fun x y r => (h x y).1 r, fun x y r S => (h x y).2 r S⟩⟩

end Restoration
