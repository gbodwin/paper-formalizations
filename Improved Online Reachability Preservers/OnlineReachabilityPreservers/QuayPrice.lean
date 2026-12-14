import OnlineReachabilityPreservers.FjordFrozen

/-! A linear charge per occupied block for the starting averages.
The three classes of blocks need not have the same size. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open Finset River
variable {M p K D q : ℕ}

theorem price (hp : 0 < p) (hm : 0 < M) (upper : K ≤ M)
    (pay : 257*M + 68*(q*(4*M/p)) ≤ 1000*K)
    (cap : 31*M ≤ 8*D) (long : 8*p ≤ M)
    (fit : 2*(q*(4*M/p)) ≤ 7*M) :
    (M:ℝ)/512 ≤ (K:ℝ) - (K:ℝ)^2/(4*(D:ℝ)) - (M:ℝ)/4 - (M:ℝ)/(4*(p:ℝ))*q := by
  let A : ℝ := ↑(q*(4*M/p))
  have m : (0:ℝ) < M := by exact_mod_cast hm
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have maxK : (K:ℝ) ≤ M := by exact_mod_cast upper
  have minK : 257*(M:ℝ) + 68*A ≤ 1000*K := by unfold A; exact_mod_cast pay
  have d : 31*(M:ℝ) ≤ 8*D := by exact_mod_cast cap
  have ar : 2*A ≤ 7*M := by unfold A; exact_mod_cast fit
  have ap : 0 ≤ A := by unfold A; positivity
  have path : (M:ℝ)/(4*(p:ℝ))*q ≤ (2/31)*A := by
    have aux : 31*M*q ≤ 8*(q*(4*M/p))*p :=
      (Nat.mul_le_mul_right q (floor_bound hp long)).trans_eq (by ring)
    have r : 31*(M:ℝ)*q ≤ 8*A*p := by unfold A; exact_mod_cast aux
    field_simp
    linarith
  have bound : (M:ℝ)/512 + (M:ℝ)/4 + (2/31)*A ≤ (K:ℝ) - (K:ℝ)^2/(4*(D:ℝ)) := by
    rw [le_sub_comm]
    apply (div_le_iff₀ (by linarith : (0:ℝ)<4*D)).mpr
    let b := (257*(M:ℝ)+68*A)/1000
    have prod := mul_nonneg (show (0:ℝ) ≤ K-b by unfold b; linarith only [minK])
      (show (0:ℝ) ≤ 31*(M:ℝ)-2*(K+b) by unfold b; linarith only [minK,maxK,m])
    have charge := mul_le_mul_of_nonneg_right d
      (show (0:ℝ) ≤ K-((M:ℝ)/512 + (M:ℝ)/4 + (2/31)*A) by linarith only [m,minK,ap])
    unfold b at prod
    nlinarith only [prod,charge,sq_nonneg (M:ℝ),mul_nonneg ap (sub_nonneg.mpr ar),
      mul_nonneg m.le (sub_nonneg.mpr ar),mul_nonneg m.le ap]
  linarith only [path,bound]

end OnlineReachabilityPreservers.Quay
