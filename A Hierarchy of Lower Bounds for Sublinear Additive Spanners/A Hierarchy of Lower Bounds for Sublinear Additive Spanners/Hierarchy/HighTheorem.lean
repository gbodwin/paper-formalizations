import Hierarchy.HighCount
set_option autoImplicit false
namespace Hierarchy.High
open Upper Filter Real
open scoped Topology
noncomputable section
variable {γ k K : ℕ}

theorem threshold (γ : ℕ) (hk : 0 < k) {c : ℝ} (hc : c < 2 / (k : ℝ)^power (k+1)) :
    ∀ᶠ r : ℕ in atTop, c * (len γ r k : ℝ)^power (k+1) < 2 * (r : ℝ)^k := by
  have hh := (lt_div_iff₀ (by positivity : 0 < (k : ℝ)^power (k+1))).mp hc
  have hl : Tendsto (fun r : ℕ => (k : ℝ)+(k+γ : ℝ)/r) atTop (𝓝 (k : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).add
      (tendsto_natCast_atTop_atTop.const_div_atTop (k+γ : ℝ))
  have hz : Tendsto (fun r : ℕ => c * ((k : ℝ)+(k+γ : ℝ)/r)^power (k+1)) atTop
      (𝓝 (c*(k : ℝ)^power (k+1))) :=
    tendsto_const_nhds.mul (hl.rpow_const (Or.inl (by positivity)))
  filter_upwards [hz.eventually_lt_const hh, eventually_ge_atTop (1:ℕ)] with r h hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have l : (len γ r k : ℝ) = ((k : ℝ) + (k+γ : ℝ)/r) * (r : ℝ)^(k+1) := by
    unfold len
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [l, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hr'.le, show ((k+1 : ℕ) : ℝ)*power (k+1) = (k : ℝ) by
      unfold power; push_cast; field_simp; ring, Real.rpow_natCast,← mul_assoc]
  exact mul_lt_mul_of_pos_right h (by positivity)

/-- A layered base case gives a slightly stronger constant than 5.3.
The lower bound is for all sufficiently large exact vertex counts. -/
theorem layered (hg : 0 < γ) (gc : Conjecture γ) (hk : 0 < k)
    {α c : ℝ} (hα : α < 1+1/(den γ k:ℝ)) (hc : c < 2/(k:ℝ)^power (k+1))
    (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c*(d:ℝ)^power (k+1)) →
      ∀ s, Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨r,g,hr,hd⟩ := ((threshold γ hk hc).and
    ((eventually_ge_atTop (2*γ+2)).and (eventually_ge_atTop D))).exists
  have l : D ≤ len γ r k := (hd.trans (Nat.le_self_pow hk.ne' r)).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  filter_upwards [exact_n hg gc hr hα] with n hn
  intro f hf
  apply hn f
  push_cast
  linarith only [g,hf _ l]

/-- Theorem 5.3 in the exponent-loss interpretation, for any strict
constant below the stated threshold. -/
theorem theorem_5_3 (hg : 0 < γ) (gc : Conjecture γ) (hk : 2 ≤ K)
    {α c : ℝ} (hα : α < 1+1/(den γ (K-1):ℝ))
    (hc : c < 2/((γ:ℝ)*(K-1:ℕ))^power K) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c*(d:ℝ)^power K) →
      ∀ s, Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  cases K with
  | zero => omega
  | succ k =>
    apply layered hg gc (by omega) hα _ D
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have he : 0 ≤ power (k+1) := by
      unfold power
      push_cast
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
    apply hc.trans_le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow hp.le (le_mul_of_one_le_left hp.le (by exact_mod_cast hg)) he)
end
end Hierarchy.High
