import OnlineReachabilityPreservers.SeparatorCriterion
import OnlineReachabilityPreservers.SeparatorRadius

/-! It suffices to compare the maxima on families of bounded incidence
diameter. The test itself requires no cleaning and no expansion assumption. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {k C : ℕ}

/-- Compare only simultaneous indexed and distinct half maximizers
whose incidences are connected by short chains. -/
def ShortTest (k C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, LiteralHalf k rows →
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) →
      Short rows → mass rows ≤ C*B

theorem short_of_printed (claim : Printed k C) : ShortTest k C := by
  intro n p B hn hp full rows good _ _
  obtain ⟨H,T,half,wit,_,bound⟩ := claim hn hp ⟨rows,good⟩
  exact (half.2 rows good).trans (bound.trans (Nat.mul_le_mul_left C (wit.bound full)))

theorem ShortTest.no_expanding (test : ShortTest k C) : ¬ ExpandingFailure k C := by
  rintro ⟨n,p,B,hn,hp,full,_,_,rows,lit,best,high,_,_,_,_,exp⟩
  have short := exp.short (fun i => (lit.2.1 i).2)
  have low := test hn hp full rows lit best short
  exact high.not_ge (low.trans (Nat.mul_le_mul (by omega) (by omega)))

theorem ShortTest.printed (three : 3 ≤ k) (test : ShortTest k C) :
    Printed k ((10*(C+3)+1)*(18*fullFixedCutoffLoss k)) :=
  printed_of_no_expanding three test.no_expanding

/-- The restricted comparison is equivalent to the output-average
reading of Lemma 39. Its truth for every fixed cutoff remains open. -/
theorem printed_iff_short (three : 3 ≤ k) :
    (∃ C, Printed k C) ↔ ∃ C, ShortTest k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,short_of_printed h⟩,fun ⟨_,h⟩ => ⟨_,h.printed three⟩⟩

end OnlineReachabilityPreservers.Comparison.Separator
