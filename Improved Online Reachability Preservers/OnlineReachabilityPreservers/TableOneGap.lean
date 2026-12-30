import OnlineReachabilityPreservers.OnlineSharp

/-! Table 1 and the sharp expression in Theorem 1. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.TableOne

open Filter Set

/-- The online pairwise row of Table 1, including the linear term. -/
noncomputable def printed (n p : ℝ) : ℝ :=
  n + n^(73/100:ℝ)*p^(54/100:ℝ) + n^(3/5:ℝ)*p^(7/10:ℝ)

/-- Below the square-root threshold even the first power at one demand
increases with the parameter. A linear term can cover this range. -/
theorem first_increases {n α : ℝ} (hn : 1 < n) (ha : 7/10 < α) :
    n^(27/37:ℝ) < n^((2+α)/(3+α)) := by
  apply Real.rpow_lt_rpow_of_exponent_lt hn
  rw [lt_div_iff₀ (by linarith : 0 < 3+α)]
  linarith

/-- Along the integer powers (m⁴,m³) all three table terms are O(m^4.54). -/
theorem printed_upper {m : ℝ} (hm : 1 ≤ m) :
    printed (m^4) (m^3) ≤ 3*m^(227/50:ℝ) := by
  have hm' := zero_lt_one.trans_le hm
  unfold printed
  rw [← Real.rpow_natCast_mul hm'.le 4, ← Real.rpow_natCast_mul hm'.le 3,
      ← Real.rpow_natCast_mul hm'.le 4, ← Real.rpow_natCast_mul hm'.le 3,
      ← Real.rpow_add hm', ← Real.rpow_add hm']
  push_cast
  have h : m^4 ≤ m^(227/50:ℝ) := by
    rw [← Real.rpow_natCast m 4]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have h' := Real.rpow_le_rpow_of_exponent_le hm
    (show (4:ℝ)*(3/5)+3*(7/10) ≤ 227/50 by norm_num)
  rw [show (4:ℝ)*(73/100)+3*(54/100) = 227/50 by norm_num]
  linarith only [h,h']

/-- The first power of the sharp estimate alone has a strictly larger
exponent along the same sequence, even at zero slack. -/
theorem sharp_lower {m α ε : ℝ} (hm : 1 ≤ m) (ha : α ∈ Ioo (7/10:ℝ) (701/1000))
    (he : 0 ≤ ε) :
    m^(227/50+1/3000:ℝ) ≤ (m^4)^((2+α)/(3+α)+ε)*(m^3)^(2/(3+α)) := by
  have hm' := zero_lt_one.trans_le hm
  rw [← Real.rpow_natCast_mul hm'.le 4, ← Real.rpow_natCast_mul hm'.le 3,
    ← Real.rpow_add hm']
  apply Real.rpow_le_rpow_of_exponent_le hm
  push_cast
  suffices (227/50+1/3000:ℝ) ≤ 4*((2+α)/(3+α))+3*(2/(3+α)) by linarith
  have d : 0 < 3+α := by linarith [ha.1]
  field_simp
  linarith [ha.2]

/-- No constant multiplier of the printed row absorbs even the first
sharp term on all integer inputs. This concerns the two formulas alone. -/
theorem separation {α : ℝ} (ha : α ∈ Ioo (7/10:ℝ) (701/1000))
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      C * printed ((m:ℝ)^4) ((m:ℝ)^3) <
        ((m:ℝ)^4)^((2+α)/(3+α)+ε)*((m:ℝ)^3)^(2/(3+α)) := by
  obtain ⟨N,hN,large⟩ := threshold_for_power
    (show 1 ≤ 3*C+1 by linarith) (show (0:ℝ) < 1/3000 by norm_num)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro ε he
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hN.trans hm
  have f : 3*C < (m:ℝ)^(1/3000:ℝ) := by linarith only [large m hm]
  refine lt_of_lt_of_le ?_ (sharp_lower h ha he)
  rw [Real.rpow_add (zero_lt_one.trans_le h)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (printed_upper h) hC.le) ?_
  have pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le h) (227/50:ℝ)
  linarith only [mul_lt_mul_of_pos_left f pos]

end OnlineReachabilityPreservers.TableOne
