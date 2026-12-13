import OnlineReachabilityPreservers.JointGrowth
import OnlineReachabilityPreservers.LiteralCompletion

/-! Indexed maxima at complementary budgets add to at most the
original maximum. Use ordinal sum to preserve the arrival comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P k M : ℕ} {half : Bool}

def Bound (half : Bool) (k n p B : ℕ) : Prop :=
  ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
    localOrderAdmissible half k rows → (∑ i, (rows i).length) ≤ B

theorem complementary (top : Bound half k (n+N) (p+P) M)
    (left : Fin p → List (Fin n)) (right : Fin P → List (Fin N))
    (ls : ∀ i, (left i).Nodup) (rs : ∀ i, (right i).Nodup)
    (lo : localOrderAdmissible half k left) (ro : localOrderAdmissible half k right) :
    (∑ i, (left i).length) + (∑ j, (right j).length) ≤ M := by
  let label := finSumFinEquiv (m := p) (n := P)
  let rows := finSumListRows left right
  have ss (i : Fin p ⊕ Fin P) : (sumListRows left right i).Nodup := by
    cases i with
    | inl i => exact (ls i).map Sum.inl_injective
    | inr i => exact (rs i).map Sum.inr_injective
  have simple : ∀ i, (rows i).Nodup :=
    fun i => (ss (label.symm i)).map finSumFinEquiv.injective
  have ok : localOrderAdmissible half k rows := by
    cases half
    · exact finSumListRows_full_of_simple left right ls rs lo ro
    · exact finSumListRows_half left right ls rs lo ro
  have bound := top rows simple ok
  simp only [rows,finSumListRows,List.length_map] at bound
  rw [Equiv.sum_comp label.symm (fun i => (sumListRows left right i).length),
      Fintype.sum_sum_type] at bound
  simpa [sumListRows] using bound

end OnlineReachabilityPreservers.Profile
