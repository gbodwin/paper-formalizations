import Restoration.Greedy
import Restoration.Attainment
import Mathlib.Data.Fintype.Card

/-! Explicit costs of Algorithm 1 and the boundary tests used by Algorithm 2.
The cost model charges each distance lookup, row entry, matching invocation
and neighborhood-update batch. It makes no assertion about machine timings. -/

namespace Restoration

open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {F : Finset E} {x y : V} {d : ℝ}

/-- A finite matrix, extended by empty rows outside the input. -/
def matrix (H : Distances G F) (K : Distances G ∅) (x y : V) (d : ℝ) (e : E) : Finset E :=
  if e ∈ F then testRow H K x y d e else ∅

theorem matrix_row (H : Distances G F) (K : Distances G ∅) (x y : V) (d : ℝ)
    (e : E) (he : e ∈ F) : matrix H K x y d e = neighbors G F x y d e := by
  simp only [matrix, he, ↓reduceIte, testRow_eq H K he]

def matrixReduce (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (x y : V) (d : ℝ) :=
  reduceLoop solver (matrix H K x y d) (matrix H K y x d) F (F.card+1)

/-- Number of queries when all candidate orientations are evaluated,
even if some tests can terminate early. -/
def entryQueries (e b : E) : ℕ := if b = e then 2*2 else 4*3

def tableQueries (F : Finset E) : ℕ :=
  2 * ∑ e ∈ F, ∑ b ∈ F, entryQueries e b

theorem query_bound (F : Finset E) : tableQueries F ≤ 24 * (F.card * F.card) := by
  have h : ∀ e : E, ∀ b : E, entryQueries e b ≤ 12 := by
    intro e b
    unfold entryQueries
    split <;> decide
  calc
    _ ≤ 2 * ∑ _e ∈ F, ∑ _b ∈ F, 12 := Nat.mul_le_mul_left _ (sum_le_sum fun e _ =>
      sum_le_sum fun b _ => h e b)
    _ = _ := by
      simp only [sum_const, smul_eq_mul]
      rw [← Nat.mul_assoc F.card, Nat.mul_comm (F.card * F.card), ← Nat.mul_assoc]

structure Prices where
  setup : ℕ
  distance : ℕ
  entry : ℕ
  matching : ℕ
  update : ℕ

/-- Updates are billed even in the final round. The two matrices
are built once, before the first matching call. -/
def charged (P : Prices) (F : Finset E) (rounds : ℕ) : ℕ :=
  P.setup + tableQueries F * P.distance + 2 * (F.card * F.card) * P.entry +
    rounds * (2 * P.matching + P.update)

def envelope (P : Prices) (f : ℕ) : ℕ :=
  P.setup + 24 * (f*f) * P.distance + 2 * (f*f) * P.entry +
    (f+1) * (2 * P.matching + P.update)

/-- Lemma 24 with a precomputed matrix and an explicit symbolic cost.
Use polynomial prices for shortest paths and matching with a Hall witness. -/
theorem lemma24_cost (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (h : Bound G F x y d) (P : Prices) :
    let z := matrixReduce solver H K x y d
    z.1 ⊆ F ∧ Bound G z.1 x y d ∧
    Saturates z.1 (neighbors G F x y d) ∧ Saturates z.1 (neighbors G F y x d) ∧
    1 ≤ z.2 ∧ z.2 ≤ F.card + 1 ∧ 2 * z.2 ≤ 2 * (F.card + 1) ∧
    charged P F z.2 ≤ envelope P F.card := by
  obtain ⟨sub, valid, satL, satR, lo, hi⟩ :=
    certificates solver h _ _ (matrix_row H K x y d) (matrix_row H K y x d)
  refine ⟨sub, valid, satL, satR, lo, hi, Nat.mul_le_mul_left _ hi, ?_⟩
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right P.distance (query_bound F))) le_rfl)
    (Nat.mul_le_mul_right _ hi)

/-- Mathematical existence without assuming either a distance table
or matching data. The polynomial algorithms are separate primitives. -/
theorem lemma24_exists [Fintype E] (h : Bound G F x y d) :
    ∃ D ⊆ F, Bound G D x y d ∧ Saturates D (neighbors G F x y d) ∧
      Saturates D (neighbors G F y x d) := by
  obtain ⟨solver⟩ := matcher_exists E
  obtain ⟨H⟩ := distances_exist G F
  obtain ⟨K⟩ := distances_exist G ∅
  obtain ⟨sub, valid, left, right, _⟩ := lemma24 solver H K h
  exact ⟨_, sub, valid, left, right⟩

namespace Path

variable {p : Path G} {i j r : ℕ}
variable (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)

def accepts (p : Path G) (r i j : ℕ) : Prop := (result solver H K p i j).1.card ≤ r

theorem empty_pass (p : Path G) (r i : ℕ) : accepts solver H K p r i i := by
  unfold accepts
  rw [no_shortcut_result solver H K (p.empty_valid _ _) (p.empty_valid _ _)]
  simp

theorem unit_pass (h : p.Valid F 0 p.n) (unit : UnitWeights G) (r : ℕ) (hi : i < p.n) :
    accepts solver H K p r i (i+1) := by
  unfold accepts
  rw [no_shortcut_result solver H K (h.sub (Nat.zero_le _) (Nat.le_succ i) hi le_rfl)
    (p.unit_valid unit h hi)]
  simp

theorem accepted (h : p.Valid F 0 p.n) (le : i ≤ j) (top : j ≤ p.n)
    (ok : accepts solver H K p r i j) :
    ∃ D ⊆ F, D.card ≤ r ∧ p.Valid D i j := by
  have spec := valid_result solver H K (h.sub (Nat.zero_le _) le top le_rfl)
  exact ⟨_, spec.1, ok, spec.2.1.1⟩

/-- "Path" in the algorithmic input has no repeated vertices. For
strictly positive weights this follows from shortestness alone. -/
def Simple (p : Path G) : Prop :=
  ∀ i j, i < j → j ≤ p.n → p.atV i ≠ p.atV j

theorem positive_simple (h : p.Valid F 0 p.n) (positive : ∀ e, 0 < G.w e) :
    p.Simple := by
  intro i j lt le eq
  have low := (h.sub (Nat.zero_le _) lt.le le le_rfl).2
  rw [eq] at low
  have no := low (.nil _) (by simp)
  obtain ⟨e, _, _, len⟩ := p.step i (lt.trans_le le)
  have mono := p.coord_mono lt le
  unfold width at no
  linarith only [no, len, mono, positive e]

omit [DecidableEq E] in
theorem Simple.size [Fintype V] (h : p.Simple) : p.n+1 ≤ Fintype.card V := by
  let f := fun i : Fin (p.n+1) => p.atV i
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (h i j lt (Nat.le_of_lt_succ j.isLt) eq).elim
    · exact Fin.ext same
    · exact (h j i gt (Nat.le_of_lt_succ i.isLt) eq.symm).elim
  simpa using Fintype.card_le_of_injective f inj

end Path
end
end Restoration
