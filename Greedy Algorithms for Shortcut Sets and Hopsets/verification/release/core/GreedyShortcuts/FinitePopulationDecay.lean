import GreedyShortcuts.FiniteShiftedCubicPhase

namespace GreedyShortcuts.FinitePotential

/-- Scaling the excess combines its unscaled cubic moment with the
rank-population payment floor. -/
theorem zero_after_population_scaled_floor (E : ℕ → ℕ) (U Q q : ℕ)
    (hQ : 0 < Q) (hq : 0 < q) (hmono : Antitone E)
    (hcube : ∀ i, (E i)^3 ≤ 256*U^3*(E i-E (i+1)))
    (hfloor : ∀ i, 0 < E i → Q^3 ≤ 512*q^6*(E i-E (i+1))) :
    E (2*(512*q^4*U/Q^2+1)) = 0 := by
  let P (i : ℕ) := q^2*E i
  have hP : Antitone P := fun _ _ h => Nat.mul_le_mul_left _ (hmono h)
  have hc (i : ℕ) : (P i)^3 ≤ (512*q^4)*U^3*(P i-P (i+1)) := by
    dsimp only [P]
    rw [mul_pow,← Nat.mul_sub_left_distrib]
    calc
      _ ≤ (q^2)^3*(256*U^3*(E i-E (i+1))) := Nat.mul_le_mul_left _ (hcube i)
      _ = (256*q^4)*U^3*(q^2*(E i-E (i+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hf (i : ℕ) (hi : 0 < P i) : Q^3 ≤ (512*q^4)*(P i-P (i+1)) := by
    have h : 0 < E i := Nat.pos_of_ne_zero fun h => by simp [P,h] at hi
    dsimp only [P]
    rw [← Nat.mul_sub_left_distrib]
    exact (hfloor i h).trans_eq (by ring)
  have hz := zero_after_cubic_active_floor P U Q (512*q^4) hQ (by positivity) hP hc hf
  exact (Nat.mul_eq_zero.mp hz).resolve_left (Nat.ne_of_gt (Nat.pow_pos hq))

/-- When the shifted cubic moment has coefficient at most `W^3`, the
scaled center needs order `q^4 * W / Q^2` steps. The reserve itself is
paid at the full active rate `Q^3 / (512 * q^6)`. -/
theorem zero_after_shifted_population_floor (E : ℕ → ℕ) (W reserve Q q : ℕ)
    (hQ : 0 < Q) (hmono : Antitone E)
    (hcube : ∀ i, (E i-reserve)^3 ≤ W^3*(E i-E (i+1)))
    (hfloor : ∀ i, 0 < E i → Q^3 ≤ 512*q^6*(E i-E (i+1))) :
    E (q^4*W/Q^2+1 + ((512*q^4*W*Q+512*q^6*reserve)/Q^3+1)) = 0 := by
  let P (i : ℕ) := q^2*E i
  let B := q^4*W/Q^2+1
  let numerator := 512*q^4*W*Q+512*q^6*reserve
  let C := numerator/Q^3+1
  have hP : Antitone P := fun _ _ h => Nat.mul_le_mul_left _ (hmono h)
  have hc (i : ℕ) : (P i-q^2*reserve)^3 ≤ q^4*W^3*(P i-P (i+1)) := by
    dsimp only [P]
    rw [← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib,mul_pow]
    exact (Nat.mul_le_mul_left _ (hcube i)).trans_eq (by ring)
  have hB : q^4*W < B*Q^2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos hQ 2)).mp (Nat.lt_succ_self _)
  have hmiddle := le_after_shifted_cubic_prefix P (q^2*reserve) (q^4*W^3) B (W*Q)
    (Nat.zero_lt_succ _) hP hc (by
      calc
        _ = (q^4*W)*W^2 := by ring
        _ ≤ (B*Q^2)*W^2 := Nat.mul_le_mul_right _ hB.le
        _ = _ := by ring)
  have hbudget : 512*q^6*E B < C*Q^3 := by
    calc
      _ = (512*q^4)*P B := by dsimp only [P]; ring
      _ ≤ (512*q^4)*(q^2*reserve+W*Q) := Nat.mul_le_mul_left _ hmiddle
      _ = numerator := by dsimp only [numerator]; ring
      _ < _ := (Nat.div_lt_iff_lt_mul (pow_pos hQ 3)).mp (Nat.lt_succ_self _)
  exact zero_after_linear_floor E B C (512*q^6) (Q^3) hmono hbudget hfloor

end GreedyShortcuts.FinitePotential
