import Universal.Select
import PrimeNumberTheoremAnd.MediumPNT

namespace PolynomialVFT.Universal

theorem estimate : Estimate := MediumPNT

/-- The branch and its finite budget do not require the asymptotic constant. -/
theorem linear : ∃ C : ℕ, ∀ q D : ℕ, cap q D ≤ C*q := bounded estimate

/-- Prescribed-alphabet Theorem 5.2 in the natural finite range.
The constant precedes the universe and alphabet quantifiers. -/
theorem exact_family :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (rank : V ≃ Fin (Fintype.card V)),
      ∀ q : ℕ, 2 ≤ q → q ≤ Fintype.card V →
        Interval.Family rank q (Nat.clog q (Fintype.card V)) 1 (C*q) := by
  obtain ⟨C,hC⟩ := linear
  exact ⟨C,fun _ _ rank q hq hn => weaken (construct rank hq hn rfl) (hC q _)⟩

end PolynomialVFT.Universal
