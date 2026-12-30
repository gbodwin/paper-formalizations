import Hierarchy.Sublinear

set_option autoImplicit false
namespace Hierarchy
noncomputable section
open Filter

def threshold (k : ℕ) (ε : ℝ) := (1/(ε*k))^k / 4

theorem mixed_choice {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hs : ε*(k : ℝ)^2 ≤ 1/4) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ 1/ε ∧
      ε*(length r k : ℝ) + threshold k ε ≤ 2*(r : ℝ)^k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : ε*k ≤ 1/4 := by
    have he := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ (k : ℝ)^2 by nlinarith) hε.le
    exact he.trans hs
  let x := 1/(ε*(k : ℝ))
  have hx : 0 < x := by unfold x; positivity
  have heq : x*(ε*k) = 1 := div_mul_cancel₀ _ (by positivity)
  let r := ⌊x⌋₊
  have hu : (r : ℝ) ≤ x := Nat.floor_le hx.le
  have hl : x < (r : ℝ)+1 := Nat.lt_floor_add_one _
  have hr : 0 < r := by
    have h : 1 ≤ x := by unfold x; rw [le_div_iff₀ (by positivity)]; linarith
    exact Nat.le_floor (by push_cast; exact h)
  refine ⟨r,hr,hu.trans ((div_le_div_iff₀ (by positivity) hε).mpr (by nlinarith)),?_⟩
  have hp : ε * ((k : ℝ)*(r+1 : ℝ)+1) ≤ 3/2 := by
    have h1 := mul_le_mul_of_nonneg_right hu (show 0 ≤ ε*(k : ℝ) by positivity)
    nlinarith
  have hq : (3/4 : ℝ) ≤ (1 + -(ε*k))^k := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(ε*k)) k)
    nlinarith
  have hq' : (3/4 : ℝ)*x^k ≤ (r : ℝ)^k := by
    apply le_trans (mul_le_mul_of_nonneg_right hq (pow_nonneg hx.le k))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hx.le) (by nlinarith) k
  have h3 := mul_le_mul_of_nonneg_right hp (show 0 ≤ (r : ℝ)^k by positivity)
  change ε*(length r k : ℝ) + x^k / 4 ≤ _
  unfold length
  push_cast
  linarith [show 0 ≤ x^k by positivity]

/-- Theorems 2.10 and 2.11, mixed branch. A uniform absolute factor
works once ε k² ≤ 1/4. The range includes every sufficiently small fixed
ε and every positive inverse-subpolynomial ε in this range. -/
theorem mixed {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε β : ℝ, 0 < ε → ε*(k : ℝ)^2 ≤ 1/4 →
      1/ε + 2 ≤ (n : ℝ)^η → β < threshold k ε →
      ∀ f : ℕ → ℝ, (∀ d : ℕ, f d ≤ (1+ε)*d + β) → Hard n f ((n : ℝ)^α) := by
  obtain ⟨η,hη,H⟩ := hierarchy hα
  refine ⟨η,hη,?_⟩
  filter_upwards [H] with n hn
  intro ε β hε hs hl hb f hf
  obtain ⟨r,hr,hu,hp⟩ := mixed_choice hk hε hs
  apply hn r hr (by linarith) f
  push_cast
  linarith [hf (length r k)]

/-- Contrapositive with the non-strict size budget in the paper.
Either type of universal compression requires β at least this large. -/
theorem beta_lower {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε β : ℝ, 0 < ε → ε*(k : ℝ)^2 ≤ 1/4 →
      1/ε + 2 ≤ (n : ℝ)^η → ∀ f : ℕ → ℝ, (∀ d : ℕ, f d ≤ (1+ε)*d + β) →
      ((∀ G : Graph (Fin n), ∃ E, Spanner G f E ∧ (E.card : ℝ) ≤ (n : ℝ)^α) ∨
        (∃ s : ℕ, Nonempty (Oracle (Fin n) f s) ∧ (s : ℝ) ≤ (n : ℝ)^α)) →
      threshold k ε ≤ β := by
  obtain ⟨a,ha,ha'⟩ := exists_between hα
  obtain ⟨η,hη,H⟩ := mixed hk ha'
  refine ⟨η,hη,?_⟩
  filter_upwards [H, eventually_ge_atTop (2 : ℕ)] with n hn h2
  intro ε β hε hs hl f hf hw
  by_contra! hb
  obtain ⟨⟨G,hG⟩,ho⟩ := hn ε β hε hs hl hb f hf
  have hna := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < n by exact_mod_cast h2) ha
  rcases hw with h|⟨s,⟨O⟩,he⟩
  · obtain ⟨E,hE,he⟩ := h G
    exact hna.not_ge ((hG E hE).trans he)
  · exact hna.not_ge ((ho s O).trans he)
end
end Hierarchy
