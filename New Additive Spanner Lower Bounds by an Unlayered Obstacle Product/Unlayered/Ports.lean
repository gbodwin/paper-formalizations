import Unlayered.Inner
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Unlayered.Inner
variable {r c i : ℤ} {V : Type*} {G : SimpleGraph V} {x y : V → ℤ} {s t : V}

/-- The paper takes r = c^102. This also gives the slack needed in Lemma 15. -/
theorem radius (hc : 2 ≤ c) : 2*c^2 + 2*c ≤ c^102 := by
  have h : c^4 ≤ c^102 := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ c) (by decide)
  have h' : 4 ≤ c^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg c)]

/-- Proposition 6.1 with 2r of boundary loss. -/
theorem crossing (hr : 2*c ≤ r) (hg : Uses G x y r c)
    (p : G.Walk s t) (w : ℤ) (hs : x s ≤ r) (ht : w-r ≤ x t) :
    w - 2*r ≤ p.length * r := by
  have h : ∀ ⦃u v⦄, G.Adj u v → x v - x u ≤ 0 * (x v - x u) + r := by
    intro u v e
    obtain ⟨j,hj,hh⟩ := hg e
    have h₁ := X_bounds hj hr
    have h₂ := hj.1
    have h₃ := hj.2
    rcases hh with h|h <;> omega
  linarith only [along p h,hs,ht]

/-- Proposition 6.2 with denominators cleared. -/
theorem canonical_length (hi : Valid c i) {k w : ℤ} (hk : 0 ≤ k)
    (hx : k * X r c i ≤ w) : k * (r - c) ≤ w := by
  apply le_trans _ hx
  exact mul_le_mul_of_nonneg_left (by unfold X; have := hi.1; omega) hk

/-- Definition 11, one component of the displacement. -/
def δ (s t a b : ℤ) := (t-s) - (b-a)

/-- Proposition 10, applied in each coordinate. -/
theorem update {s t a b next : ℤ} (h : t - next = b - a) :
    next = s + δ s t a b := by unfold δ; omega

/-- Integer numerator and denominator of the §6.2 potential. -/
def score (i x y : ℤ) := i*x + y
def scale (r c i : ℤ) := i * X r c i
noncomputable def Φ (r c i x y : ℤ) : ℝ :=
  (score i x y : ℝ) / scale r c i

theorem scale_pos (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i) :
    0 < scale r c i := by
  obtain ⟨h₁,h₂⟩ := hi
  have : 0 < X r c i := by unfold X; nlinarith
  exact mul_pos h₁ this

theorem potential_le (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i)
    {a b u v d : ℤ} (h : score i u v - score i a b ≤ d * scale r c i) :
    Φ r c i u v - Φ r c i a b ≤ d := by
  unfold Φ
  rw [← sub_div, div_le_iff₀ (by exact_mod_cast scale_pos hr hi)]
  exact_mod_cast h

/-- The inner cost inequality needed in Lemmas 16 and 18.
The target t plugs into the next input (u,v) by a translate of the
same k-step direction. This is the content of the same-stripe rule. -/
theorem forward (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i)
    (hg : Uses G x y r c) (p : G.Walk s t) {u v k : ℤ}
    (hs : 1 ≤ x s) (hu : 2*u ≤ r)
    (hx : x t - u = k * X r c i) (hy : y t - v = k * Y c i) :
    Φ r c i u v - Φ r c i (x s) (y s) ≤ (p.length : ℝ) - k := by
  have hh := graphDistanceWalk hr hi hg p k (by omega)
  have h₁ : u - x s = x t - x s - k * X r c i := by omega
  have h₂ : v - y s = y t - y s - k * Y c i := by omega
  rw [← h₁, ← h₂] at hh
  have h₃ : score i u v - score i (x s) (y s) ≤ (p.length - k : ℤ) * scale r c i := by
    unfold score scale
    linarith only [hh]
  simpa using potential_le hr hi h₃

/-- Lemma 14, including zero-length walks. -/
theorem stationary (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i)
    (hg : Uses G x y r c) (p : G.Walk s t)
    (hs : 1 ≤ x s) (ht : 2*x t ≤ r) :
    Φ r c i (x t) (y t) - Φ r c i (x s) (y s) ≤ (p.length : ℝ) := by
  simpa using forward hr hi hg p (k := 0) (v := y t) hs ht (by simp) (by simp)

end Unlayered.Inner
