import LiteralInit
namespace Better.Balls
open Real
theorem scales_below {β E : ℝ} (bp : 1 ≤ β) (he : 1 ≤ E) :
    ∃ b e : ℕ, 0 < b ∧ 0 < e ∧ (b:ℝ)^3 ≤ β ∧ β ≤ (2*(b:ℝ))^3 ∧
      E ≤ (e:ℝ) ∧ (e:ℝ) ≤ 2*E := by
  let b := ⌊β^(1/3:ℝ)⌋₊
  have root := one_le_rpow bp (show (0:ℝ) ≤ 1/3 by norm_num)
  have hb : 1 ≤ b := Nat.le_floor (by simpa using root)
  have lo : (b:ℝ) ≤ β^(1/3:ℝ) := Nat.floor_le (by linarith)
  have hi : β^(1/3:ℝ) ≤ 2*(b:ℝ) := by
    have v : (1:ℝ) ≤ b := by exact_mod_cast hb
    have u : β^(1/3:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have ep := Nat.le_ceil E
  refine ⟨b,⌈E⌉₊,hb,by exact_mod_cast he.trans ep,?_,?_,ep,?_⟩
  · simpa only [third (show 0 ≤ β by linarith)] using pow_le_pow_left₀ (by positivity) lo 3
  · simpa only [third (show 0 ≤ β by linarith)] using pow_le_pow_left₀ (by linarith) hi 3
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ E by linarith)]

theorem reserve_quota {β E : ℝ} {b e : ℕ} (bp : 1 ≤ β) (he : 1 ≤ E)
    (hi : β ≤ (2*(b:ℝ))^3) (le : E ≤ (e:ℝ)) :
    β^(5/3:ℝ)*E ≤ ((b^3*reserve b e:ℕ):ℝ) := by
  apply (quota_real (b := 2*b) bp he (by push_cast;exact hi) le).trans
  apply Nat.cast_le.mpr
  unfold reserve
  ring_nf
  omega

theorem literal_room {ε β : ℝ} {n D a b : ℕ}
    (ha : 0 < a) (sl : 1 ≤ ε*a) (small : D^a ≤ n) (hd : 2 ≤ D) (lo : (b:ℝ)^3 ≤ β) :
    allowance b (8*D) 512 ≤ ⌊β*(n:ℝ)^(26*ε)⌋₊ := by
  apply le_trans _ ((threshold_room (b := b) ha sl small hd).trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_right lo (by positivity))))
  unfold allowance reachCost internalFactor radiusCost multiplicity
  have x := Nat.mul_le_mul_left (b^3) (show D ≤ D^2 from Nat.le_self_pow (by decide) _)
  have y := Nat.mul_le_mul_left (b^3) (show 1 ≤ D by omega)
  ring_nf at *
  omega

theorem literal_error {ε β : ℝ} {n b D : ℕ}
    (pos : 0 < ε) (hn : 0 < n) (bp : 1 ≤ β)
    (lo : (b:ℝ)^3 ≤ β) (d : (D:ℝ) ≤ (n:ℝ)^ε) :
    (↑(2*radiusCost b (8*D)+⌊β*(n:ℝ)^(26*ε)⌋₊):ℝ) ≤ 129*β*(n:ℝ)^(26*ε) := by
  have be : 0 < β := by linarith
  have hi := d.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith : ε ≤ 26*ε))
  have bound := mul_le_mul lo hi (by positivity) be.le
  unfold radiusCost
  push_cast
  linarith only [bound,Nat.floor_le (show 0 ≤ β*(n:ℝ)^(26*ε) by positivity)]
end Better.Balls
