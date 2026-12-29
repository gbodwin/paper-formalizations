import PathDiscrepancy.Minimax
import PathDiscrepancy.Layered
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Approved correction to arXiv:2401.15781v4, p. 12, Lemma 3.7.
Chazelle and Lvov [20], Discrete Comput. Geom. 26 (2001), p. 221.
The bound itself is an explicit external premise. The conversions between
attained hereditary discrepancy and restriction witnesses are proved here. -/
namespace PathDiscrepancy.Historical
open Finset FiniteMatrix
universe u v

/-- For 0 < c, exp (log c * x) is the real power c^x. -/
noncomputable def threshold (c : ℝ) (n T Q : ℕ) : ℝ :=
  (1/4) * Real.exp (Real.log c * ((n:ℝ) * Q / (T:ℝ)^2)) * Real.sqrt ((T:ℝ) / n)

/-- Reference [20], in witness form. The one constant precedes all
matrix choices. P indexes rows and S indexes columns. -/
def ChazelleLvov : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ {V : Type u} {I : Type v} [DecidableEq V] (P : Finset I) (S : Finset V)
      (row : I → Finset V), (∀ i ∈ P, row i ⊆ S) → P.card ≤ S.card →
      0 < traceOne P S row →
      ∃ Y ⊆ S, ∀ b : V → Bool, ∃ i ∈ P,
        threshold c S.card (traceOne P S row) (traceTwo P S row) ≤
          ((linearAnswer Y (row i) b).natAbs : ℝ)

section
variable {V : Type u} {I : Type v} [DecidableEq V]
  {P : Finset I} {S : Finset V} {row : I → Finset V}

theorem denominators (pos : 0 < traceOne P S row) :
    P.Nonempty ∧ 0 < (S.card : ℝ) ∧ 0 < (traceOne P S row : ℝ)^2 := by
  have hp : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at pos
    simp [traceOne,gram] at pos
  have hs : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at pos
    simp [traceOne] at pos
  exact ⟨hp,Nat.cast_pos.mpr (card_pos.mpr hs),pow_pos (Nat.cast_pos.mpr pos) 2⟩

theorem witness_iff (hp : P.Nonempty) (d : ℝ) :
    (∃ Y ⊆ S, ∀ b : V → Bool, ∃ i ∈ P, d ≤ ((linearAnswer Y (row i) b).natAbs : ℝ)) ↔
      d ≤ (hereditary S (disc P row) : ℝ) := by
  constructor
  · rintro ⟨Y,sub,h⟩
    obtain ⟨b,hb⟩ := minimizer (peak P row Y)
    obtain ⟨i,hi,bound⟩ := h b
    apply bound.trans
    apply Nat.cast_le.mpr
    have step : (linearAnswer Y (row i) b).natAbs ≤ peak P row Y b :=
      le_sup (f := fun j => (linearAnswer Y (row j) b).natAbs) hi
    exact (step.trans_eq hb).trans (le_sup (f := disc P row) (mem_powerset.mpr sub))
  intro h
  obtain ⟨Y,sub,eq⟩ := worst S (disc P row)
  rw [← eq] at h
  refine ⟨Y,sub,fun b => ?_⟩
  obtain ⟨i,hi,attain⟩ := exists_mem_eq_sup P hp (fun j => (linearAnswer Y (row j) b).natAbs)
  exact ⟨i,hi,h.trans (Nat.cast_le.mpr ((minimum_le (peak P row Y) b).trans_eq attain))⟩

end

/-- Corrected Lemma 3.7 in the paper's maximum-norm notation. -/
theorem lemma_three_seven (ext : ChazelleLvov.{u,v}) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {V : Type u} {I : Type v} [DecidableEq V] (P : Finset I) (S : Finset V)
        (row : I → Finset V), (∀ i ∈ P, row i ⊆ S) → P.card ≤ S.card →
        0 < traceOne P S row →
        threshold c S.card (traceOne P S row) (traceTwo P S row) ≤
          (hereditary S (disc P row) : ℝ) := by
  obtain ⟨c,hc,lt,estimate⟩ := ext
  refine ⟨c,hc,lt,?_⟩
  intro V I _ P S row inside shape pos
  exact (witness_iff (denominators pos).1 _).mp (estimate P S row inside shape pos)

end PathDiscrepancy.Historical
