import OnlineReachabilityPreservers.WindowStripSkeleton

/-! Integral positions for the two ends of an arm. A single difference
encodes both endpoints and cannot equal the sum of two differences. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip

variable {d : ℕ}

def rankLeft (i : Fin d) : ℤ := i.val
def rankRight (j : Fin d) : ℤ := 2*(d:ℤ)^2 + d*j.val

def gap (i j : Fin d) : ℤ := rankRight j - rankLeft i

theorem gap_range (i j : Fin d) :
    2*(d:ℤ)^2-d < gap i j ∧ gap i j ≤ 3*(d:ℤ)^2-d := by
  unfold gap rankRight rankLeft
  have upper : (d:ℤ)*j.val + d ≤ (d:ℤ)^2 := by
    rw [sq,← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have zero : (0:ℤ) ≤ d*j.val := by positivity
  omega

theorem gap_pos (i j : Fin d) : 0 < gap i j := by
  have hd := i.isLt
  have low : (d:ℤ) ≤ (d:ℤ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by omega) (by omega)
  have := (gap_range i j).1
  omega

theorem gap_two (i j a b c e : Fin d) : gap i j < gap a b + gap c e := by
  have hd := i.isLt
  have low : (d:ℤ) ≤ (d:ℤ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by omega) (by omega)
  have := (gap_range i j).2
  have := (gap_range a b).1
  have := (gap_range c e).1
  omega

theorem gap_inj {i j k l : Fin d} (eq : gap i j = gap k l) : i = k ∧ j = l := by
  have order (x y a b : Fin d) (lt : x < y) : gap a x < gap b y := by
    have step : (d:ℤ)*x.val+d ≤ (d:ℤ)*y.val := by
      rw [← mul_add_one]
      exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    unfold gap rankRight rankLeft
    omega
  rcases lt_trichotomy j l with h|h|h
  · exact (order j l i k h).ne eq |>.elim
  · subst l
    unfold gap rankRight rankLeft at eq
    exact ⟨Fin.ext (by omega),rfl⟩
  exact (order l j k i h).ne eq.symm |>.elim

end OnlineReachabilityPreservers.WindowStrip
