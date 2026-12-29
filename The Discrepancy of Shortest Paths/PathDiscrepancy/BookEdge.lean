import PathDiscrepancy.BookBudget
import PathDiscrepancy.EdgeCell

namespace PathDiscrepancy.Entropy
open Ordered Finset
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {R : Type*} [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} {w : V → V → R} {K : ℕ}

theorem book_edge (ext : Book.{u} K)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x)
    (nn : NoNegative a w) (T : V → V → List V)
    (unique : ∀ x y, uniqueSimple a w x y (T x y)) :
    ∃ c : Sym2 V → Bool, ∀ x y,
      (∑ e ∈ Edges.row (T x y), sign (c e)).natAbs^4 ≤
        coefficient (5*K*245760*64^5) * Fintype.card V :=
  general_edge (from_book ext) sym ws nn T unique

end PathDiscrepancy.Entropy

