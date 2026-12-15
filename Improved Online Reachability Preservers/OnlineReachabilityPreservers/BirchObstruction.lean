import OnlineReachabilityPreservers.BirchRobust

/-! Quantitative necessary conditions for failure of original-average cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p k r d : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

def DenseAfter (paths : Fin p → List (Fin n)) (half : Bool) (k t : ℕ) : Prop :=
  let M := ∑ i, (paths i).length
  ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
    let R := cells (pieces paths) A B
    5*M ≤ 6*R.card ∧ ∀ Z, 30*(Z : Finset _).card ≤ M →
      4*M ≤ 5*(R \ Z).card ∧
      t*(R \ Z).card < (supports (pieces paths) half k (R \ Z)).card

def Clean (paths : Fin p → List (Fin n)) (half : Bool) (k : ℕ) : Prop :=
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 120*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean

theorem necessary (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (safe : localOrderAdmissible half r (pieces paths)) {t : ℕ}
    (enough : 61 ≤ 96*Larch.rate (2*r+1) (2*k*t))
    (fail : ¬ Clean paths half k) : DenseAfter paths half k t := by
  have bad : ¬ Budget paths half k := fun paid =>
    fail (regularization_list_frozen_of_split_budget paths ss hn hp dense long paid)
  obtain ⟨A,B,va,pb,large,after⟩ := residual paths ss hn hp dense long safe enough bad
  refine ⟨A,B,va,pb,large,?_⟩
  intro Z small
  obtain ⟨good,strict⟩ := after Z small
  have h := strict.trans_le upper
  rw [mul_assoc] at h
  exact ⟨good,lt_of_mul_lt_mul_left' h⟩

theorem half_six_obstruction (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (fail : ¬ Clean paths true 6) : DenseAfter paths true 6 6 :=
  necessary paths ss hn hp dense long (half_safe ss free unique) robust_twelve fail

theorem full_eight_obstruction (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : BridgeFree (Before paths) 8)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (fail : ¬ Clean paths false 8) : DenseAfter paths false 8 12 :=
  necessary paths ss hn hp dense long (full_safe ss free unique) robust_fourteen fail

theorem after_seven_obstruction (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (safe : BridgeFree (Before (pieces paths)) 7)
    (fail : ¬ Clean paths false 8) : DenseAfter paths false 8 30 :=
  necessary (half := false) (k := 8) (t := 30) (r := 7) paths ss hn hp dense long safe robust_sixteen fail

end OnlineReachabilityPreservers.Birch
