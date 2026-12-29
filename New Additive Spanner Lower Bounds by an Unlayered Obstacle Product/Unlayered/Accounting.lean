import Unlayered.Ports
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

namespace Unlayered.Accounting
open Finset
noncomputable section
abbrev Point := ℝ × ℝ

/-- Definitions 6–10. Positions are the outer lattice coordinates of the
successive input ports. Distances and length differences are signed. -/
def vector (x : ℕ → Point) (i : ℕ) := x (i+1) - x i
def norm (v : Point) : ℝ := Real.sqrt (v.1^2 + v.2^2)
def projection (v u : Point) := (u.1*v.1 + u.2*v.2) / norm v
def distance (v : Point) (x : ℕ → Point) (i : ℕ) := projection v (vector x i)
def unitLength (cost span : ℝ) := cost / span
def delta (L d cost : ℝ) := cost - L*d
def amortized (L d cost change : ℝ) := delta L d cost - change

theorem total_distance (v : Point) (x : ℕ → Point) (n : ℕ) :
    ∑ i ∈ range n, distance v x i = projection v (x n - x 0) := by
  have e (i : ℕ) : distance v x i = projection v (x (i+1)) - projection v (x i) := by
    simp only [distance, vector, projection, Prod.fst_sub, Prod.snd_sub]
    ring
  simp_rw [e]
  rw [sum_range_sub (fun j => projection v (x j)) n]
  simp only [projection, Prod.fst_sub, Prod.snd_sub]
  ring

theorem canonical_projection {v : Point} (hv : 0 < norm v) (m : ℕ) :
    projection v ((m : ℝ)*v.1,(m : ℝ)*v.2) = m * norm v := by
  have hn : norm v ^ 2 = v.1^2 + v.2^2 := Real.sq_sqrt (by positivity)
  apply (div_eq_iff hv.ne').mpr
  dsimp only
  linarith only [congrArg ((m : ℝ) * ·) hn]

variable {n m : ℕ} {d cost φ : ℕ → ℝ} {L D C B ε : ℝ}

/-- Proposition 2. -/
theorem total_delta (hd : ∑ i ∈ range n, d i = D) (hp : 0 < D)
    (cost : ℕ → ℝ) (C : ℝ) :
    ∑ i ∈ range n, delta (unitLength C D) (d i) (cost i) =
      (∑ i ∈ range n, cost i) - C := by
  simp only [delta, unitLength, sum_sub_distrib, ← mul_sum, hd, div_mul_cancel₀ C hp.ne']

/-- Proposition 3 in a form also applicable to a segment with different ports. -/
theorem telescope (L : ℝ) (d cost φ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, amortized L (d i) (cost i) (φ (i+1)-φ i) =
      (∑ i ∈ range n, cost i) - L * (∑ i ∈ range n, d i) - (φ n - φ 0) := by
  simp only [amortized, sum_sub_distrib _ (fun i => φ (i+1)-φ i), sum_range_sub]
  simp only [delta, sum_sub_distrib, ← mul_sum]

/-- Lemma 11 with the crossing estimate supplied separately. -/
theorem backward (hL : 0 ≤ L) (hd : D ≤ 0) (hc : B ≤ C) :
    B ≤ delta L D C := by
  unfold delta
  linarith only [hc,mul_nonpos_of_nonneg_of_nonpos hL hd]

/-- Lemma 12 after bounding the projection of the zigzag. -/
theorem zigzag {z u : ℝ} (hL : 0 ≤ L) (hd : D ≤ u)
    (hc : 2*z ≤ C) (hz : L*u ≤ z) : z ≤ delta L D C := by
  unfold delta
  linarith [mul_le_mul_of_nonneg_left hd hL]

/-- Lemma 13, retaining explicit projection loss and crossing slack. -/
theorem different {σ r loss : ℝ} (hL : 0 ≤ L) (hd : D ≤ r*(1-σ))
    (hc : L*r-loss ≤ C) : L*r*σ-loss ≤ delta L D C := by
  unfold delta
  linarith [mul_le_mul_of_nonneg_left hd hL]

/-- Proposition 9 with explicit factors. -/
theorem compare {a : ℝ} (ha : |a| ≤ delta L D C / 2) :
    delta L D C / 2 ≤ amortized L D C a ∧
    amortized L D C a ≤ 3 * delta L D C / 2 := by
  unfold amortized
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  constructor <;> linarith

/-- A good move takes q forward extensions (0 for stationary, 1 for Forward-S).
Projection is measured in units of the reference outer step.
B includes both the canonical inner length and the extension length. -/
def Good (B d cost change : ℝ) (q : ℕ) :=
  d ≤ (q : ℝ) ∧ q*B + change ≤ cost

theorem good_nonneg {a : ℝ} {q : ℕ} (hb : 0 ≤ B) (hg : Good B D C a q) :
    0 ≤ amortized B D C a := by
  unfold amortized delta
  linarith only [hg.2, mul_le_mul_of_nonneg_left hg.1 hb]

/-- Lemma 16 with the inner estimate proved on graph walks. -/
theorem sameStripe {r c i : ℤ} {V : Type*} {G : SimpleGraph V}
    {x y : V → ℤ} {s t : V} (hr : 2*c^2 + 2*c ≤ r) (hi : Inner.Valid c i)
    (hg : Inner.Uses G x y r c) (p : G.Walk s t) {u v k : ℤ}
    (hs : 1 ≤ x s) (hu : 2*u ≤ r)
    (hx : x t - u = k * Inner.X r c i) (hy : y t - v = k * Inner.Y c i)
    (hd : D ≤ 1) (z : ℝ) :
    Good (k + z) D (p.length + z)
      (Inner.Φ r c i u v - Inner.Φ r c i (x s) (y s)) 1 := by
  unfold Good
  simp only [Nat.cast_one, one_mul]
  exact ⟨hd, by linarith only [Inner.forward hr hi hg p hs hu hx hy]⟩

/-- Lemma 17. -/
theorem expensive (hd : ∑ i ∈ range n, d i = (m : ℝ)) (hp : φ n = φ 0)
    (hn : ∀ i ∈ range n, 0 ≤ amortized B (d i) (cost i) (φ (i+1)-φ i))
    (he : ∃ i ∈ range n, ε ≤ amortized B (d i) (cost i) (φ (i+1)-φ i)) :
    m*B + ε ≤ ∑ i ∈ range n, cost i := by
  obtain ⟨i,hi,he⟩ := he
  have hh := he.trans (single_le_sum hn hi)
  rw [telescope,hd,hp] at hh
  linarith

/-- Lemma 18. Strict projection loss at one step forces another whole extension.
The inner-cost argument in fact gains an entire canonical move. -/
theorem extra {q : ℕ → ℕ} (hd : ∑ i ∈ range n, d i = (m : ℝ)) (hp : φ n = φ 0)
    (hb : 0 ≤ B)
    (hg : ∀ i ∈ range n, Good B (d i) (cost i) (φ (i+1)-φ i) (q i))
    (he : ∃ i ∈ range n, d i < (q i : ℝ)) :
    m*B + B ≤ ∑ i ∈ range n, cost i := by
  have hh := sum_lt_sum (fun i hi => (hg i hi).1) he
  rw [hd, ← Nat.cast_sum] at hh
  have hq : m < ∑ i ∈ range n, q i := by exact_mod_cast hh
  have hq' : (m : ℝ) + 1 ≤ ∑ i ∈ range n, (q i : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Nat.succ_le_of_lt hq
  have hc := sum_le_sum (fun i hi => (hg i hi).2)
  rw [sum_add_distrib, ← sum_mul, sum_range_sub, hp] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hq' hb]

/-- Lemma 19 at the level of a decomposed walk. -/
theorem detour {q : ℕ → ℕ} (hd : ∑ i ∈ range n, d i = (m : ℝ)) (hp : φ n = φ 0)
    (hε : 0 ≤ ε) (hb : ε ≤ B)
    (hc : ∀ i ∈ range n, Good B (d i) (cost i) (φ (i+1)-φ i) (q i) ∨
      ε ≤ amortized B (d i) (cost i) (φ (i+1)-φ i))
    (hoff : ∃ i ∈ range n, d i < (q i : ℝ) ∨
      ε ≤ amortized B (d i) (cost i) (φ (i+1)-φ i)) :
    m*B + ε ≤ ∑ i ∈ range n, cost i := by
  by_cases he : ∃ i ∈ range n, ε ≤ amortized B (d i) (cost i) (φ (i+1)-φ i)
  · apply expensive hd hp _ he
    intro i hi
    exact (hc i hi).elim (good_nonneg (hε.trans hb)) (hε.trans ·)
  · push Not at he
    have hg := fun i hi => (hc i hi).resolve_right (he i hi).not_ge
    obtain ⟨i,hi,h⟩ := hoff
    have hh := extra hd hp (hε.trans hb) hg ⟨i,hi,h.resolve_right (he i hi).not_ge⟩
    linarith
end
end Unlayered.Accounting
