import OnlineReachabilityPreservers.TurnResidual
import OnlineReachabilityPreservers.NineFanMaximum
import OnlineReachabilityPreservers.WindowArcResidual

/-! Intersect the earlier tests with the new small separating sets.
Both directions concern a uniform retention constant at the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Comparison RowBand
variable {t b r d B a C : ℕ}

section
open LastArc

def Six (b r d B a C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ original : Family n p,
    LiteralHalf 6 original → HalfMaximum n p 6 (mass original) → Hard original 6 b r →
    (∃ src rows, Stage original src rows) →
    (∀ src rows, Stage original src rows → Thick original src rows b r) →
    Expensive original r d B → Barriers original 2 a → Flat n p 6 (mass original) C

theorem at_six (b r d B a : ℕ) :
    (∃ C, WindowRemaining b r d B C) ↔ ∃ C, Six b r d B a C := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ hn hp rows lit top hard stage thick costly _ =>
      h hn hp rows lit top hard stage thick costly⟩
  rintro ⟨C,h⟩
  refine ⟨max C (4 * shortCost 0 (a*a)),?_⟩
  intro n p hn hp rows lit top hard stage thick costly
  by_cases small : Barriers rows 2 a
  · exact (h hn hp rows lit top hard stage thick costly small).weaken (le_max_left ..)
  have pos : 0 < mass rows := by have := hard.1.1; omega
  have clean := short_easy (fun i => (lit.2.1 i).2) lit.2.2 (by decide) hn hp pos small
  exact (clean.flat pos).weaken (le_max_right ..)

theorem six_literal (pb : 0 < b) (r d B a : ℕ) :
    (∃ C, Literal 6 C) ↔ ∃ C, Six b r d B a C :=
  (window_literal_iff pb r d B).trans (at_six ..)

theorem six_indexed (pb : 0 < b) (r d B a : ℕ) :
    (∃ C, Indexed 6 C) ↔ ∃ C, Six b r d B a C :=
  (window_indexed_iff pb r d B).trans (at_six ..)
end

section
open NineFan TerminalNine

def Nine (t r a C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → p^3 ≤ n^2 →
    ∀ rows : Family n p, LiteralHalf 9 rows → HalfMaximum n p 9 (mass rows) →
    TerminalNine.Hard rows r → Saturated rows t r → Barriers rows 4 a →
    Output n p (mass rows) C

theorem at_nine (pt : 0 < t) (pr : 0 < r) (a : ℕ) :
    (∃ C, Claim C) ↔ ∃ C, Nine t r a C := by
  rw [NineFan.criterion pt pr]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ hn hp few rows valid top hard sat _ => h hn hp few rows valid top hard sat⟩
  rintro ⟨C,h⟩
  refine ⟨max C (18 * narrowCost 5 0 (a*a)),?_⟩
  intro n p hn hp few rows valid top hard sat
  by_cases small : Barriers rows 4 a
  · exact (h hn hp few rows valid top hard sat small).weaken (le_max_left ..)
  obtain ⟨H,other,dense,_⟩ := half_exists (k:=9) hp (NarrowBudget.feasible few)
  obtain ⟨u,ok,eq⟩ := other.1
  have enough : n ≤ mass rows := dense.trans (eq ▸ top.2 u ok)
  have clean := narrow_easy (h:=5) (fun i => (valid.2.1 i).2) valid.2.2 (by decide)
    hn hp few (hn.trans_le enough) small
  have result : Output n p (mass rows) (18 * narrowCost 5 0 (a*a)) :=
    distinct valid (by decide) hn hp enough clean
  exact result.weaken (le_max_right ..)
end

end OnlineReachabilityPreservers.WindowPair.Turn
