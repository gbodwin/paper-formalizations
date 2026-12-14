import OnlineReachabilityPreservers.CascadeCleaning
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin

/-! A charge for a length-capped subfamily using its actual vertex support. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {n p M K : ℕ}

def Result (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn out) k ∧
    M ≤ 1024*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

noncomputable def fee (M n : ℕ) : ℝ := (M:ℝ)/(4*n)

theorem pay (M : ℕ) (pos : 0 < n) : fee M n*n = (M:ℝ)/4 := by
  have : (n:ℝ) ≠ 0 := by positivity
  unfold fee
  field_simp

theorem price (pos : 0 < n) (high : 8*n < M) : 15*fee M n ≤ ((4*M/n : ℕ):ℝ) := by
  have width : 15*M ≤ 4*(4*M/n*n) := by
    have := four_average_width_product (M := M) pos
    omega
  rw [fee,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show ((4*M/n : ℕ):ℝ)*(4*n) = 4*(((4*M/n : ℕ):ℝ)*n) by ring]
  exact_mod_cast width

theorem copies (pos : 0 < n) (high : 8*n < M) :
    fee M n*(K/(4*M/n) : ℕ) ≤ (K:ℝ)/15 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<15)).mpr
  rw [mul_right_comm,mul_comm (fee M n)]
  refine (mul_le_mul_of_nonneg_right (price pos high) (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm]
  exact_mod_cast Nat.div_mul_le_self K (4*M/n)

theorem wide {v c : ℕ} (hn : 0 < n) (high : 8*n < M)
    (many : n < v + K/(4*M/n)) (small : 15*K < 8*M)
    (margin : fee M n*v + fee M p*c < 7*(K:ℝ)/8) :
    (M:ℝ)/1024 ≤ (K:ℝ)-(K:ℝ)^2/(12*(M:ℝ))-(M:ℝ)/4-fee M p*c := by
  have m0 : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have k0 : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have h : (M:ℝ)/4 ≤ fee M n*v + K/15 := by
    rw [← pay M hn]
    have f : 0 ≤ fee M n := by unfold fee; positivity
    have t : (n:ℝ) ≤ v + ((K/(4*M/n) : ℕ):ℝ) := by exact_mod_cast many.le
    exact (mul_le_mul_of_nonneg_left t f).trans (by rw [mul_add]; gcongr; exact copies hn high)
  have h' : 15*(K:ℝ) < 8*M := by exact_mod_cast small
  have upper : (K:ℝ)^2/(12*(M:ℝ)) ≤ 2*K/45 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h'.le k0]
  have charge : 0 ≤ fee M p*c := by unfold fee; positivity
  linarith

end OnlineReachabilityPreservers.Terrace
