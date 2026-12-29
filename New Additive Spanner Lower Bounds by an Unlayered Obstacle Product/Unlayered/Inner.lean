import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer inner graph of §5.1. All the estimates in this module hold
for every subgraph using the indicated step vectors, including after pruning. -/
namespace Unlayered.Inner

def X (r c i : ℤ) := r - c + i
def Y (c i : ℤ) := (c * (c + 1) - i * (i - 1)) / 2

def Valid (c i : ℤ) := 1 ≤ i ∧ i ≤ c

variable {r c i j : ℤ}

theorem twiceY (c i : ℤ) : 2 * Y c i = c * (c + 1) - i * (i - 1) := by
  have h (n : ℤ) : 2 ∣ n * (n + 1) := by
    rcases (show 2 ∣ n ∨ 2 ∣ n + 1 by omega) with h₁ | h₂
    · exact dvd_mul_of_dvd_left h₁ _
    · exact dvd_mul_of_dvd_right h₂ _
  apply Int.mul_ediv_cancel'
  have h₁ := h c
  have h₂ : 2 ∣ i * (i - 1) := by simpa [mul_comm] using h (i - 1)
  omega

theorem Y_bounds (hi : Valid c i) : 0 ≤ Y c i ∧ Y c i ≤ c^2 := by
  obtain ⟨ha,hb⟩ := hi
  constructor <;> nlinarith [twiceY c i]

theorem X_bounds (hi : Valid c i) (hr : 2*c ≤ r) :
    r ≤ 2 * X r c i ∧ X r c i ≤ r := by
  unfold X
  unfold Valid at hi
  omega

theorem parabola (c i j : ℤ) :
    2 * (Y c j - Y c i + i * (j - i)) = -(j - i) * (j - i - 1) := by
  linarith only [twiceY c j, twiceY c i]

theorem consecutive (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

def Step (r c dx dy : ℤ) : Prop :=
  ∃ j, Valid c j ∧
    ((dx = X r c j ∧ dy = Y c j) ∨ (dx = -X r c j ∧ dy = -Y c j))

/-- Both adjacent supporting lines bound every signed generator. -/
theorem support (hr : 2*c ≤ r) (hi : Valid c i) {dx dy : ℤ}
    (h : Step r c dx dy) :
    dy - Y c i ≤ -i * (dx - X r c i) ∧
    dy - Y c i ≤ -(i-1) * (dx - X r c i) := by
  obtain ⟨j,hj, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
  · unfold X
    constructor <;> linarith only [parabola c i j, consecutive (j-i), consecutive (i-j)]
  · have hy := (Y_bounds hi).1
    have hy' := (Y_bounds hj).1
    have hx := (X_bounds hi hr).1
    have hx' := (X_bounds hj hr).1
    obtain ⟨a,b⟩ := hi
    have hh : -X r c j - X r c i ≤ 0 := by omega
    constructor <;> exact le_trans (by omega : -Y c j - Y c i ≤ 0)
      (mul_nonneg_of_nonpos_of_nonpos (by omega) hh)

variable {V : Type*} {G : SimpleGraph V} {x y : V → ℤ} {s t : V}

def Uses (G : SimpleGraph V) (x y : V → ℤ) (r c : ℤ) :=
  ∀ ⦃u v⦄, G.Adj u v → Step r c (x v - x u) (y v - y u)

/-- Every affine bound on a single edge adds along graph walks. -/
theorem along {a b : ℤ} (p : G.Walk s t)
    (h : ∀ ⦃u v⦄, G.Adj u v → y v - y u ≤ a * (x v - x u) + b) :
    y t - y s ≤ a * (x t - x s) + p.length * b := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h e, ih]

theorem walk_support (hr : 2*c ≤ r) (hi : Valid c i)
    (hg : Uses G x y r c) (p : G.Walk s t) :
    let dx := x t - x s - p.length * X r c i
    let dy := y t - y s - p.length * Y c i
    dy ≤ -i * dx ∧ dy ≤ -(i-1) * dx := by
  have bound (a : ℤ) (ha : a = i ∨ a = i-1) :
      y t - y s - p.length * Y c i ≤ -a * (x t - x s - p.length * X r c i) := by
    have h : ∀ ⦃u v⦄, G.Adj u v →
        y v - y u ≤ -a * (x v - x u) + (Y c i + a * X r c i) := by
      intro u v e
      have hs := support hr hi (hg e)
      rcases ha with rfl|rfl <;> linarith only [hs.1, hs.2]
    linarith only [along p h]
  exact ⟨bound _ (.inl rfl), bound _ (.inr rfl)⟩

/-- Proposition 11. -/
theorem delta₂ (k d c i : ℤ) :
    (k + d) * Y c i - k * Y c i = d * Y c i := by ring

/-- §6.3, Propositions 13–15 together. The right supporting line
suffices when d ≤ 0. When d ≥ 1, the other gains the missing slack. -/
theorem deviation {dx dy d X₀ Y₀ : ℤ}
    (hy : 0 ≤ Y₀) (hsize : 2*Y₀ + r ≤ 2*X₀) (hr : 0 ≤ r)
    (hx : 2*dx ≤ r)
    (h₁ : dy - d*Y₀ ≤ -i * (dx - d*X₀))
    (h₂ : dy - d*Y₀ ≤ -(i-1) * (dx - d*X₀)) :
    dy ≤ i * (d*X₀ - dx) := by
  rcases le_or_gt d 0 with hd|hd
  · linarith only [h₁, mul_nonpos_of_nonpos_of_nonneg hd hy]
  · have h : 0 ≤ X₀ - Y₀ := by omega
    have hh := mul_nonneg (show 0 ≤ d-1 by omega) h
    linarith only [h₂, hh, hx, hsize]

/-- Lemma 15, with the positive denominator cleared, for any walk.
Only the upper bound on horizontal deviation is needed. -/
theorem graphDistanceWalk (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i)
    (hg : Uses G x y r c) (p : G.Walk s t) (k : ℤ)
    (hx : 2 * (x t - x s - k * X r c i) ≤ r) :
    y t - y s - k * Y c i ≤
      i * (((p.length : ℤ) - k) * X r c i - (x t - x s - k * X r c i)) := by
  have hri : 2*c ≤ r := by linarith [sq_nonneg c]
  have hs := walk_support hri hi hg p
  have hY := Y_bounds hi
  have h := hi.1
  have hi' := hi.2
  apply deviation hY.1 _ _ hx
  · linarith only [hs.1]
  · linarith only [hs.2]
  · unfold X
    linarith [hY.2]
  · omega

theorem graphDistance (hr : 2*c^2 + 2*c ≤ r) (hi : Valid c i)
    (hg : Uses G x y r c) (hp : G.Reachable s t) (k : ℤ)
    (hx : 2 * (x t - x s - k * X r c i) ≤ r) :
    y t - y s - k * Y c i ≤
      i * (((G.dist s t : ℤ) - k) * X r c i - (x t - x s - k * X r c i)) := by
  obtain ⟨p,hp⟩ := hp.exists_walk_length_eq_dist
  rw [← hp]
  exact graphDistanceWalk hr hi hg p k hx

end Unlayered.Inner
