import Hierarchy.Paper
set_option autoImplicit false
open Filter
open scoped Classical
namespace Hierarchy.Source
noncomputable section

/-- Subpolynomial upper growth, including all constant positive accuracies
when applied to their reciprocals. Positivity is a separate hypothesis. -/
def Slow (u : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, u n ≤ (n : ℝ)^a

theorem Slow.room {u : ℕ → ℝ} (h : Slow u) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, u n + 2 ≤ (n : ℝ)^a := by
  have hp : 0 < a/2 := by positivity
  filter_upwards [h _ hp, (power_growth hp).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1 : ℕ)] with n hn hg h1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast h1
  change (2:ℝ) ≤ (n:ℝ)^(a/2) at hg
  have e : (n:ℝ)^a = (n:ℝ)^(a/2) * (n:ℝ)^(a/2) := by
    rw [← Real.rpow_add hn0, add_halves]
  rw [e]
  nlinarith

theorem constant (c : ℝ) : Slow (fun _ => c) := by
  intro a ha
  exact (power_growth ha).eventually (eventually_ge_atTop c)

variable {k : ℕ} {α c : ℝ} {ε : ℕ → ℝ}

/-- At every sufficiently large order, test a single prescribed
construction distance for any growing subpolynomial scale r. -/
theorem at_scale (hk : 0 < k) (hα : α < exponent (k+1))
    (hc : c < 2 / (k : ℝ)^power (k+1)) {r : ℕ → ℕ}
    (hs : Slow (fun n => r n)) (hr : Tendsto r atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      f (length (r n) k) ≤ (length (r n) k:ℝ) +
        c * (length (r n) k:ℝ)^power (k+1) → PaperBound n f α := by
  obtain ⟨η,hη,h⟩ := hierarchy hα
  obtain ⟨δ,hδ,u⟩ := slack hk hc
  filter_upwards [h, hs.room hη, hr.eventually u,
    hr.eventually (eventually_ge_atTop 1)] with n g l b t
  intro f hf
  apply Hard.paper
  apply g (r n) t l f
  push_cast
  linarith [show 0 ≤ δ * (r n:ℝ)^k by positivity]

/-- Section 2, mixed branch, written with the paper's n-dependent ε.
The rate condition does not require ε to tend to zero. -/
theorem mixed_scales (hk : 0 < k) (hα : α < exponent (k+1))
    (hp : ∀ᶠ n in atTop, 0 < ε n ∧ ε n * (k : ℝ)^2 ≤ 1/4)
    (hs : Slow (fun n => 1/ε n)) :
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, β < threshold k (ε n) →
      ∀ f : ℕ → ℝ, (∀ d : ℕ, f d ≤ (1+ε n)*d + β) → PaperBound n f α := by
  obtain ⟨η,hη,h⟩ := mixed hk hα
  filter_upwards [h, hp, hs.room hη] with n g p s
  exact fun β b f hf => (g _ β p.1 p.2 s b f hf).paper

/-- A non-strict size budget on either compression model forces the
absolute factor 1/4 in the additive lower bound. -/
theorem beta_scales (hk : 0 < k) (hα : α < exponent (k+1))
    (hp : ∀ᶠ n in atTop, 0 < ε n ∧ ε n * (k : ℝ)^2 ≤ 1/4)
    (hs : Slow (fun n => 1/ε n)) :
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, ∀ f : ℕ → ℝ, (∀ d : ℕ, f d ≤ (1+ε n)*d + β) →
      ((∀ G : SimpleGraph (Fin n), ∃ H, Preserves G H f ∧
        (H.edgeFinset.card : ℝ) ≤ (n : ℝ)^α) ∨
        (∃ s : ℕ, Nonempty (DistanceOracle (Fin n) f s) ∧ (s : ℝ) ≤ (n : ℝ)^α)) →
      threshold k (ε n) ≤ β := by
  classical
  obtain ⟨a,ha,ha'⟩ := exists_between hα
  filter_upwards [mixed_scales hk ha' hp hs, eventually_ge_atTop (2:ℕ)] with n h hn
  intro β f hf model
  by_contra! hb
  obtain ⟨⟨G,hG⟩,ho⟩ := h β hb f hf
  have hi := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < n by exact_mod_cast hn) ha
  rcases model with s|⟨m,⟨O⟩,hm⟩
  · obtain ⟨H,hH,hc⟩ := s G
    exact hi.not_ge ((hG H hH).trans hc)
  · exact hi.not_ge ((ho m O).trans hm)
end
end Hierarchy.Source
