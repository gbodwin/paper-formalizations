import OnlineReachabilityPreservers.ConsequenceCompression

/-! Theorem 43 bounds the indexed full maximum. In the range of
demand counts above n squared the elementary edge cap suffices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn

noncomputable def sharp (n p : ℝ) : ℝ :=
  n+n^(3/4:ℝ)*p^(1/2:ℝ)+n^(2-Real.sqrt 2)*p^(1/Real.sqrt 2)

theorem vertexPower : 2-2*(1/Real.sqrt 2) = 2-Real.sqrt 2 := by
  have pos := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
  have eq : 2/Real.sqrt 2 = Real.sqrt 2 := (div_eq_iff pos.ne').mpr
    (by rw [← pow_two,Real.sq_sqrt (by norm_num)])
  rw [← mul_div_assoc,mul_one,eq]

theorem sharp_lower {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) : n ≤ sharp n p :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ n^(3/4:ℝ)*p^(1/2:ℝ))).trans
    (le_add_of_nonneg_right (by positivity))

theorem sharp_middle {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) (small : p ≤ n^2) :
    offlineRate (1/Real.sqrt 2) n p ≤ sharp n p := by
  have le : 1/Real.sqrt 2 ≤ 1 := by
    have s := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) s.le).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    exact (div_le_iff₀ s).mpr (by linarith)
  have demand := pairs_le_mixed le hn hp small
  unfold offlineRate sharp
  rw [← vertexPower]
  have hF : 0 ≤ n^(3/4:ℝ)*p^(1/2:ℝ) := by positivity
  have hG : 0 ≤ n^(2-2*(1/Real.sqrt 2))*p^(1/Real.sqrt 2) := by positivity
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

theorem sharp_large {n p : ℝ} (hn : 0 < n) (large : n^2 ≤ p) : n^2 ≤ sharp n p := by
  let b := 1/Real.sqrt 2
  have pos : 0 ≤ b := by unfold b; positivity
  have pow := Real.rpow_le_rpow (sq_nonneg n) large pos
  rw [← Real.rpow_natCast_mul hn.le 2] at pow
  push_cast at pow
  have hp := (sq_nonneg n).trans large
  unfold sharp
  rw [← vertexPower]
  calc
    _ = n^(2:ℝ) := (Real.rpow_two n).symm
    _ = n^(2-2*b)*n^(2*b) := by
      rw [← Real.rpow_add hn,show 2-2*b+2*b = 2 by ring]
    _ ≤ n^(2-2*b)*p^b := mul_le_mul_of_nonneg_left pow (by positivity)
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem indexed_sharp :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃n p B : ℕ⦄, FullMaximum n p 4 B →
      0 < p → (p : ℝ) ≤ (n : ℝ)^2 → (B : ℝ) ≤ sharp n p*K := by
  obtain ⟨K,hK,all⟩ := theorem43_list_limit.{0}
  refine ⟨K,hK,?_⟩
  intro n p B full hp cap
  obtain ⟨rows,ss,free,rfl⟩ := full.1
  have bound := all (Fin n) p rows ss free
  rw [Fintype.card_fin,← Nat.cast_sum] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (sharp_middle (Nat.cast_nonneg _) (Nat.cast_pos.mpr hp) cap) (zero_le_one.trans hK))

end OnlineReachabilityPreservers.Comparison
