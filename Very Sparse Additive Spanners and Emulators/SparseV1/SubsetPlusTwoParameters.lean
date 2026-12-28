import SparseV1.SubsetPlusTwoConstruction
namespace SlackSparsification.SubsetPlusTwo
open Finset SimpleGraph
/-- Clustering costs ≤2nd and purchases cost ≤6sq, with qd≤n and s≤d². -/
theorem integer_subset_budget (n s d q : ℕ) (hqd : q * d ≤ n) (hs : s ≤ d ^ 2) :
    2 * n * d + 6 * s * q ≤ 8 * n * d := by
  have ha := Nat.mul_le_mul_right q hs
  have hb := Nat.mul_le_mul_right d hqd
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- The terminal-pair construction proved in SubsetPlusTwoFold. -/
def IntegerSubsetConstruction (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (d : ℕ), 0 < d → S.card ≤ d ^ 2 →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card ≤ 8 * Fintype.card V * d ∧
      ∀ s ∈ S, ∀ t ∈ S, H.edist s t ≤ G.edist s t + 2

end SlackSparsification.SubsetPlusTwo
