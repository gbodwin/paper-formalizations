import OnlineReachabilityPreservers.ZoneGlintUniform

/-! At cutoff four the same full witness works throughout the exponent region. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
theorem bounds :
    ∃ C ≥ (1:ℝ), ∀ {n p : ℕ}, 0 < n → 0 < p →
      (∃ rows : Family n p, LiteralHalf 4 rows) →
      ∃ H T, HalfMaximum n p 4 H ∧ Witness n p 4 T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*Elm.cost n p*(T:ℝ) ∧
        (p ≤ n → (H:ℝ) ≤ C*(n:ℝ)^(1/12:ℝ)*(T:ℝ)) ∧
        (n ≤ p → (H:ℝ) ≤ C*(p:ℝ)^(3983/40000:ℝ)*(T:ℝ)) ∧
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Region a b →
          (H:ℝ) ≤ C*((n:ℝ)^a * (p:ℝ)^b)*(T:ℝ)) := by
  obtain ⟨C,hC,all⟩ := printed
  refine ⟨C,hC,?_⟩
  intro n p hn hp ok
  obtain ⟨H,T,half,w,under,keep⟩ := all hn hp ok
  have bound {c : ℝ} (le : cost n p ≤ c) : (H:ℝ) ≤ C*c*(T:ℝ) :=
    keep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (zero_le_one.trans hC)) (Nat.cast_nonneg _))
  obtain ⟨old,v,r⟩ := ranges hn hp
  exact ⟨H,T,half,w,under,bound old,fun e => bound (v e),fun e => bound (r e),
    fun _ _ ha hb s => bound (mixed hn hp ha hb s)⟩

theorem examples : Region (339/10000) (1483/20000) ∧
    Region (3983/70000) (3983/70000) ∧ 3983/40000 < (10627/100000:ℝ) := by
  norm_num [Region]

end
end OnlineReachabilityPreservers.FourFrontier
