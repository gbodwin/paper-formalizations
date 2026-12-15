import OnlineReachabilityPreservers.BirchCases

/-! Failure forces dense obstructions even after an arbitrary small set of cells is removed. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p k r d : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem mean_after {M : ℕ} {U : Finset (I × V)}
    (safe : localOrderAdmissible half r rows)
    (large : 4*M ≤ 5*U.card)
    (cost : ∑ e ∈ supports rows half k U, e.card ≤ d*U.card)
    (enough : 61 ≤ 96*Larch.rate (2*r+1) d) : Pays rows half k M U := by
  have edges (e) (m : e ∈ supports rows half k U) : 2*r+1 ≤ Larch.w e := by
    have := (lengths m safe).1
    unfold Larch.w
    omega
  have ratio : 4*(M : ℝ) ≤ 5*U.card := by exact_mod_cast large
  unfold Pays
  linarith only [ratio,mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α := ℝ) U.card),
    Larch.average (fun _ => inside) edges cost]

theorem residual (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (safe : localOrderAdmissible half r (pieces paths))
    (enough : 61 ≤ 96*Larch.rate (2*r+1) d)
    (fail : ¬ Budget paths half k) :
    let M := ∑ i, (paths i).length
    ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
      let R := cells (pieces paths) A B
      5*M ≤ 6*R.card ∧ ∀ Z, 30*(Z : Finset _).card ≤ M →
        4*M ≤ 5*(R \ Z).card ∧
        d*(R \ Z).card < ∑ e ∈ supports (pieces paths) half k (R \ Z), e.card := by
  obtain ⟨A,B,va,pb,large⟩ := trim paths ss hn hp dense long rfl
  refine ⟨A,B,va,pb,large,?_⟩
  let R := cells (pieces paths) A B
  intro Z small
  have good : 4*(∑ i, (paths i).length) ≤ 5*(R \ Z).card := by
    have bound : R.card - Z.card ≤ (R \ Z).card := le_card_sdiff ..
    change 5*(∑ i, (paths i).length) ≤ 6*R.card at large
    omega
  exact ⟨good,lt_of_not_ge fun cheap =>
    fail ⟨A,B,va,pb,_,sdiff_subset,mean_after safe good cheap enough⟩⟩

end OnlineReachabilityPreservers.Birch
