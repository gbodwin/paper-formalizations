import OnlineReachabilityPreservers.NineFanCleaning

/-! A bounded number of marked bridges per occurrence suffices.
For the general question one can demand both local tests at once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

open RowBand
variable {r : ℕ}

/-- The cover may depend on the occurrence. There is no bound here on
the number of size-ten bridges which miss the specified interior point. -/
theorem few_marked
    (cover : ∀ ⦃i v⦄, v ∈ rows i → ∃ C : Finset (Bridge (Before rows) 8),
      C.card < t^2 ∧ ∀ B, Marked rows i v B → B ∈ C) :
    ¬ Saturated rows t 1 := by
  classical
  intro h
  have small := h rows (fun _ => List.Sublist.refl _) (by simp)
  have same : outside rows t = rows := by
    funext i
    refine List.filter_eq_self.mpr ?_
    intro v on
    obtain ⟨C,lt,all⟩ := cover on
    exact decide_eq_true fun g => lt.not_ge (Grid.count g C all)
  rw [same,one_mul] at small
  exact lt_irrefl _ small

theorem missing (absent : ∀ ⦃i v⦄, v ∈ rows i → ∀ B, ¬ Marked rows i v B) :
    ¬ Saturated rows 1 1 := by
  apply few_marked
  exact fun _ _ on => ⟨∅,by simp,fun B h => (absent on B h).elim⟩

def Remaining (t r C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → p^3 ≤ n^2 →
    ∀ rows : Family n p, LiteralHalf 9 rows → HalfMaximum n p 9 (mass rows) →
    Hard rows r → Saturated rows t r → Output n p (mass rows) C

theorem criterion (pt : 0 < t) (pr : 0 < r) :
    (∃ C, Claim C) ↔ ∃ C, Remaining t r C := by
  rw [TerminalNine.criterion pr]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ hn hp few rows valid top hard _ => h hn hp few rows valid top hard⟩
  rintro ⟨C,h⟩
  refine ⟨max C (18 * (cost t r * TerminalNine.loss 1)),?_⟩
  intro n p hn hp few rows valid top hard
  by_cases sat : Saturated rows t r
  · exact (h hn hp few rows valid top hard sat).weaken (le_max_left ..)
  obtain ⟨H,other,dense,_⟩ := half_exists (k:=9) hp (NarrowBudget.feasible few)
  obtain ⟨w,ok,eq⟩ := other.1
  have enough : n ≤ mass rows := dense.trans (eq ▸ top.2 w ok)
  exact (literal valid hn hp few pt enough sat).weaken (le_max_right ..)

end OnlineReachabilityPreservers.NineFan
