import OnlineReachabilityPreservers.StraitBall

/-! Subtract the label charge once, then grow at the original rate. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p d k C B M D e j : ℕ} {rows : Family n p} {S : Finset (Fin p × Fin n)}
  {X : Finset (Fin n)} {I : Finset (Fin p)}

def charge (M : ℕ) (X : Finset (Fin n)) (I : Finset (Fin p)) :=
  (2*divisor M+1)*toll M X I

theorem Minimum.spread_step (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (S : Finset (Fin p × Fin n)) (X : Finset (Fin n)) (I : Finset (Fin p)) :
    let M := mass rows
    let A := fun i => (spread (pieceIncidences rows univ) S X I i).card
    ∀ d, 2*A (d+1) ≤ M → A d ≤ 2*divisor M*(A (d+1)-A d) + charge M X I := by
  intro M A d small
  let E := pieceIncidences rows univ
  let T := E \ spread E S X I (d+1)
  have inside : spread E S X I (d+1) ⊆ E := filter_subset _ _
  have dec : T.card = M - A (d+1) :=
    (card_sdiff_of_subset inside).trans (by rw [show E.card = M from pieceIncidences_card ss univ])
  have le : A d ≤ A (d+1) := card_le_card (spread_le E S X I (Nat.le_succ d))
  have cut := spread_split E S X I d
  have fee := h.masked ss legal (filter_subset _ _) sdiff_subset
    (show A d + T.card ≤ M by omega) cut.1 cut.2
  change min (A d) T.card ≤ 2*divisor M*(M-A d-T.card) + charge M X I at fee
  rw [min_eq_left (by omega : A d ≤ T.card),show M-A d-T.card = A (d+1)-A d by omega] at fee
  exact fee

theorem after_charge {A : ℕ → ℕ} (incr : Monotone A) (pos : 0 < D)
    (step : ∀ i, 2*A (i+1) ≤ M → A i ≤ D*(A (i+1)-A i) + e)
    (large : M < 2^(j+1)*(A 0-e)) : M < 2*A (j*D) := by
  by_contra! small
  have base : e < A 0 := by
    by_contra! low
    simp [Nat.sub_eq_zero_of_le low] at large
  have inc : Monotone (fun i => A i-e) := fun i l le => Nat.sub_le_sub_right (incr le) _
  have grow (i : ℕ) (under : 2*(A (i+1)-e) ≤ M-2*e) :
      A i-e ≤ D*((A (i+1)-e)-(A i-e)) := by
    have a := base.trans_le (incr (Nat.zero_le i))
    have b := incr (show i ≤ i+1 by omega)
    have := base.trans_le (incr (Nat.zero_le (j*D)))
    have pay := step i (by omega)
    rw [show A (i+1)-e-(A i-e) = A (i+1)-A i by omega]
    omega
  have copies (l : ℕ) (le : l ≤ j) : 2^l*(A 0-e) ≤ A (l*D)-e := by
    induction l with
    | zero => simp
    | succ l ih =>
      have lim := incr (Nat.mul_le_mul_right D le)
      rw [Nat.succ_mul] at lim
      rw [pow_succ,Nat.succ_mul,Nat.mul_comm (2^l),Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (double inc pos grow (l*D) (by omega))
  have := copies j le_rfl
  rw [pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc] at large
  omega

end OnlineReachabilityPreservers.Comparison.Separator
