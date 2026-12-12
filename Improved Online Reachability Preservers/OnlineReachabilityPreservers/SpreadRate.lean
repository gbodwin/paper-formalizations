import OnlineReachabilityPreservers.SpreadCleaning
import OnlineReachabilityPreservers.LocalOfflineBound

/-! Reduction from any two monomials whose four powers are at least one half. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RateCleaning
open Finset

structure Powers where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  loA : 1/2 ≤ a
  loB : 1/2 ≤ b
  loC : 1/2 ≤ c
  loD : 1/2 ≤ d

noncomputable def Powers.cross (P : Powers) (n p : ℕ) : ℝ :=
  (n:ℝ)^P.a*(p:ℝ)^P.b + (n:ℝ)^P.c*(p:ℝ)^P.d

variable {n p u v t : ℕ} {half : Bool} {k : ℕ} {P : Powers} {K : ℝ}

private theorem scale_power {x p q b : ℝ} (one : 1 ≤ x) (nonneg : 0 ≤ q)
    (le : q*x^2 ≤ p) (exp : 1/2 ≤ b) : x*q^b ≤ p^b := by
  have pos : 0 ≤ x := by linarith
  have a : x ≤ (x^2)^b := by
    rw [← Real.rpow_natCast_mul pos]
    exact (Real.rpow_one x).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le one (by norm_num; linarith))
  calc
    _ ≤ (x^2)^b*q^b := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg nonneg _)
    _ = (q*x^2)^b := by rw [Real.mul_rpow nonneg (sq_nonneg x),mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg nonneg (sq_nonneg _)) le (by linarith)

private theorem shrink_term {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (nu : u ≤ n) (pv : v ≤ p) (pos : 0<t) (small : t^2*v ≤ p ∨ t^2*u ≤ n) :
    (t:ℝ)*((u:ℝ)^a*(v:ℝ)^b) ≤ (n:ℝ)^a*(p:ℝ)^b := by
  have one : (1:ℝ) ≤ t := by exact_mod_cast pos
  rcases small with h|h
  · rw [mul_left_comm]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast nu) (by linarith))
      (scale_power one (by positivity) (by rw [mul_comm]; exact_mod_cast h) hb)
      (by positivity) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul (scale_power one (by positivity) (by rw [mul_comm]; exact_mod_cast h) ha)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast pv) (by linarith))
    (by positivity) (by positivity)

theorem Powers.shrink (P : Powers) (nu : u ≤ n) (pv : v ≤ p) (pos : 0<t)
    (small : t^2*v ≤ p ∨ t^2*u ≤ n) :
    (t:ℝ)*P.cross u v ≤ P.cross n p := by
  unfold cross
  rw [mul_add]
  exact add_le_add (shrink_term P.loA P.loB nu pv pos small)
    (shrink_term P.loC P.loD nu pv pos small)

def Bound (half : Bool) (n p : ℕ) (P : Powers) (K : ℝ) : Prop :=
  ∀ u ≤ n, ∀ v ≤ p, ∀ rows : Fin v → List (Fin u), (∀ i, (rows i).Nodup) →
    localOrderAdmissible half 4 rows →
    (∑ i, ((rows i).length:ℝ)) ≤ K*((n:ℝ)+p+P.cross u v)

theorem Bound.spread (bound : Bound half n p P K) (hk : 0 ≤ K) (four : 4 ≤ k)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible half k rows) (pos : 0<t)
    (large : 8*K*((n:ℝ)+p) ≤ ∑ i, ((rows i).length:ℝ))
    (fit : 8*K*P.cross n p ≤ (t:ℝ)*∑ i, ((rows i).length:ℝ)) :
    IncidenceSpread rows (t^2) := by
  intro T sub small
  obtain ⟨cut,nd,allowed,mass⟩ := power_restrict_incidences rows ss ok T sub
  have low : localOrderAdmissible half 4 cut := by
    cases half
    · exact fun _ h => allowed (h.trans four)
    exact fun _ h => allowed (h.trans four)
  have nu : (T.image Prod.snd).card ≤ n := by simpa using card_le_univ (T.image Prod.snd)
  have pv : (T.image Prod.fst).card ≤ p := by simpa using card_le_univ (T.image Prod.fst)
  have estimate := bound _ nu _ pv cut nd low
  have size : (∑ i, ((cut i).length:ℝ)) = T.card := by exact_mod_cast mass
  rw [size] at estimate
  have tp : (0:ℝ)<t := by exact_mod_cast pos
  have realBound : 4*(T.card:ℝ) ≤ ∑ i, ((rows i).length:ℝ) := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [mul_le_mul_of_nonneg_left estimate tp.le, mul_le_mul_of_nonneg_left large tp.le,
      mul_le_mul_of_nonneg_left (P.shrink nu pv pos small) hk, fit]
  exact_mod_cast realBound

end OnlineReachabilityPreservers.RateCleaning
