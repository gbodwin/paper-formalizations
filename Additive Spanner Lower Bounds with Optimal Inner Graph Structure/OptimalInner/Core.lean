import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A.2, A.3, A.9, A.10. Integral coordinates for the authorized repair.
m = q², f = u², ν = q u, c = 16 m, a = 400 q³ u².
Directions are taken in [12m,16m). Coordinates start at zero. -/

namespace OptimalInner.Core
abbrev Pt := ℤ × ℤ

def Dir (m w : ℤ) : Prop := 12*m ≤ w ∧ w < 16*m
def Seed (m : ℤ) (b : Pt) : Prop := 0 ≤ b.1 ∧ b.1 < m ∧ 0 ≤ b.2 ∧ b.2 < m
def Grid (m f : ℤ) (p : Pt) : Prop :=
  0 ≤ p.1 ∧ p.1 < 100*m*f ∧ 0 ≤ p.2 ∧ p.2 < 1600*m^2*f

def point (w : ℤ) (b : Pt) (k j : ℤ) : Pt :=
  (b.1 + k + j*w, b.2 + 2*w*k + j*w^2)

def score (w : ℤ) (p : Pt) : ℤ := 2*w*p.1 - p.2

theorem at_point (w : ℤ) (b : Pt) (k j : ℤ) :
    score w (point w b k j) = score w b + j*w^2 := by
  unfold score point
  dsimp
  ring

theorem inside {m w f k j : ℤ} {b : Pt} (hm : 0 < m) (hf : 0 < f)
    (hw : Dir m w) (hb : Seed m b) (hk : 0 ≤ k) (hk' : k < m*f)
    (hj : 0 ≤ j) (hj' : j ≤ f) : Grid m f (point w b k j) := by
  rcases hw with ⟨hw,hw'⟩
  rcases hb with ⟨bx,bx',byy,by'⟩
  have wp : 0 < w := by omega
  have mf : m ≤ m*f := by nlinarith
  have mf' : m*f ≤ m^2*f := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (mul_nonneg hm.le hf.le)]
  have jw := mul_le_mul hj' hw'.le wp.le hf.le
  have wk := mul_le_mul hw'.le hk'.le hk (by omega)
  have jw' := mul_le_mul hj' (pow_le_pow_left₀ wp.le hw'.le 2) (sq_nonneg w) hf.le
  unfold Grid point
  dsimp
  refine ⟨by linarith [mul_nonneg hj wp.le], by linarith, ?_, ?_⟩
  · linarith [mul_nonneg wp.le hk, mul_nonneg hj (sq_nonneg w)]
  · linarith

theorem gap {m w v : ℤ} (hm : 0 < m) (hw : Dir m w) (hv : Dir m v) :
    96*m^2 ≤ 2*w*v-v^2 := by
  have hp : 8*m ≤ 2*w-v := by linarith [hw.1,hv.2]
  nlinarith only [mul_le_mul hp hv.1 (by linarith [hm]) (by linarith [hm])]

theorem seed_bound {m w : ℤ} {b : Pt} (hm : 0 < m) (hw : Dir m w) (hb : Seed m b) :
    -m ≤ score w b ∧ score w b ≤ 32*m^2 := by
  unfold score
  rcases hb with ⟨h₁,h₂,h₃,h₄⟩
  have hp : 0 ≤ w := by linarith [hw.1]
  constructor
  · linarith [mul_nonneg hp h₁]
  · linarith [mul_le_mul hw.2.le h₂.le h₁ (by omega)]

/-- Even one step in any selected direction exits a fixed source set. -/
theorem exit_seed {m w v : ℤ} {b d : Pt} (hm : 0 < m) (hw : Dir m w)
    (hv : Dir m v) (hb : Seed m b) (hd : Seed m d) (k l : ℤ) :
    point w d l 0 ≠ ((point w b k 0).1 + v, (point w b k 0).2 + v^2) := by
  intro h
  have he := congrArg (score w) h
  rw [at_point] at he
  have hz : score w (((point w b k 0).1 + v, (point w b k 0).2 + v^2)) =
      score w b + (2*w*v-v^2) := by
    unfold score point
    dsimp
    ring
  rw [hz] at he
  nlinarith [gap hm hw hv, (seed_bound hm hw hb).1, (seed_bound hm hw hd).2]

/-- Uniqueness at *all* levels proves edge privacy, including levels
separated by more than one step. -/
theorem unique_level {m w k l i j : ℤ} {b d : Pt} (hm : 0 < m) (hw : Dir m w)
    (hb : Seed m b) (hd : Seed m d) (eq : point w b k i = point w d l j) :
    i = j := by
  have he := congrArg (score w) eq
  rw [at_point, at_point] at he
  have low := gap hm hw hw
  obtain ⟨b₁,b₂⟩ := seed_bound hm hw hb
  obtain ⟨d₁,d₂⟩ := seed_bound hm hw hd
  rcases lt_trichotomy i j with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_right (show i + 1 ≤ j by omega) (sq_nonneg w)]
  · exact h
  · nlinarith [mul_le_mul_of_nonneg_right (show j + 1 ≤ i by omega) (sq_nonneg w)]

theorem unique_band {m w k l i j : ℤ} {b d : Pt} (hm : 0 < m) (hw : Dir m w)
    (hb : Seed m b) (hd : Seed m d) (eq : point w b k i = point w d l j) :
    b = d ∧ k = l ∧ i = j := by
  have hij := unique_level hm hw hb hd eq
  subst j
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  simp only [point] at hx hy
  have hkl : k = l := by
    have hw' : 0 < w := by linarith [hw.1]
    rcases lt_trichotomy k l with h | h | h
    · linarith [hb.2.2.2, hd.2.2.1, hw.1,
        mul_le_mul_of_nonneg_left (show k+1 ≤ l by omega) hw'.le]
    · exact h
    · linarith [hd.2.2.2, hb.2.2.1, hw.1,
        mul_le_mul_of_nonneg_left (show l+1 ≤ k by omega) hw'.le]
  subst l
  exact ⟨Prod.ext (by linarith) (by linarith), rfl, rfl⟩

/-- The directed orientation is recoverable from the abscissae. -/
theorem private_step {m w v k l i j : ℤ} {b d : Pt} (hm : 0 < m)
    (hw : Dir m w) (hv : Dir m v) (hb : Seed m b) (hd : Seed m d)
    (edge : (point w b k i = point v d l j ∧ point w b k (i+1) = point v d l (j+1)) ∨
      (point w b k i = point v d l (j+1) ∧ point w b k (i+1) = point v d l j)) :
    w = v ∧ b = d ∧ k = l ∧ i = j := by
  rcases edge with ⟨h,h'⟩ | ⟨h,h'⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.fst h'
    simp only [point] at h₁ h₂
    have e : w = v := by linarith
    subst v
    exact ⟨rfl, unique_band hm hw hb hd h⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.fst h'
    simp only [point] at h₁ h₂
    linarith [hw.1,hv.1]

end OptimalInner.Core
