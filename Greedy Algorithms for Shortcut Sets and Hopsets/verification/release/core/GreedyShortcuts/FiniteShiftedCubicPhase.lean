import GreedyShortcuts.FiniteCubicDecay

/-! A cubic comparison for the excess above a fixed reserve still gives
a two-stage bound when every active transition pays a raw floor. -/
namespace GreedyShortcuts.FinitePotential

/-- Truncating at the reserve preserves the cubic recurrence on every
prefix whose last term stays above the reserve. -/
theorem le_after_shifted_cubic_prefix (E : ℕ → ℕ) (reserve K B radius : ℕ)
    (hB : 0 < B) (hmono : Antitone E)
    (hcube : ∀ i, (E i-reserve)^3 ≤ K*(E i-E (i+1)))
    (hbudget : K ≤ B*radius^2) : E B ≤ reserve+radius := by
  let P := fun i => E i-reserve
  by_contra! hlarge
  have hprefix (i : ℕ) (hi : i ≤ B-1) :
      (P i)^3 ≤ K*(P i-P (i+1)) := by
    have hnext : E B ≤ E (i+1) := hmono (by omega)
    have heq : P i-P (i+1) = E i-E (i+1) := by
      dsimp only [P]
      have hle := hmono (Nat.le_succ i)
      omega
    rw [heq]
    exact hcube i
  have hdecay := cubic_reciprocal_decay_prefix P K
    (fun _ _ h => Nat.sub_le_sub_right (hmono h) _) (B-1) hprefix
  rw [show B-1+1 = B by omega] at hdecay
  have hp : radius < P (B-1) := by
    have hind := hmono (show B-1 ≤ B by omega)
    dsimp only [P]
    omega
  have hs : radius^2 < (P (B-1))^2 := Nat.pow_lt_pow_left hp (by decide)
  exact (Nat.mul_lt_mul_of_pos_left hs hB).not_ge (hdecay.trans hbudget)

/-- A positive clipped account cannot last through a block whose
minimum total payment exceeds the entire account at the block start. -/
theorem zero_after_linear_floor (E : ℕ → ℕ) (B C factor payment : ℕ)
    (hmono : Antitone E) (hbudget : factor*E B < C*payment)
    (hfloor : ∀ i, 0 < E i → payment ≤ factor*(E i-E (i+1))) : E (B+C) = 0 := by
  by_contra hn
  have hpos : 0 < E (B+C) := Nat.pos_of_ne_zero hn
  have tally : ∀ j ≤ C, factor*E (B+j) + j*payment ≤ factor*E B := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hhere : 0 < E (B+j) := hpos.trans_le (hmono (by omega))
      have hspend := hfloor (B+j) hhere
      rw [Nat.add_assoc B j 1] at hspend
      have hprev := ih (by omega)
      have hnext := Nat.add_sub_of_le (hmono (show B+j ≤ B+(j+1) by omega))
      nlinarith
  exact hbudget.not_ge ((Nat.le_add_left _ _).trans (tally C le_rfl))

/-- The first block lowers the account to the reserve plus \(RU\).
The second block spends at most that much under the active floor. -/
theorem zero_after_shifted_cubic_reserve (E : ℕ → ℕ) (U K reserve Q R : ℕ)
    (hQ : 0 < Q) (hR : 0 < R) (hmono : Antitone E)
    (hcube : ∀ i, (E i-reserve)^3 ≤ K*U^2*(E i-E (i+1)))
    (hfloor : ∀ i, 0 < E i → Q^2 ≤ 25*(E i-E (i+1))) :
    E (K/R^2+1 + (25*(R*U+reserve)/Q^2+1)) = 0 := by
  let B := K/R^2+1
  let C := 25*(R*U+reserve)/Q^2+1
  have hBR : K < B*R^2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos hR 2)).mp (Nat.lt_succ_self _)
  have hmiddle := le_after_shifted_cubic_prefix E reserve (K*U^2) B (R*U)
    (Nat.zero_lt_succ _) hmono hcube (by rw [mul_pow,← mul_assoc]; exact Nat.mul_le_mul_right _ hBR.le)
  have hCQ : 25*(R*U+reserve) < C*Q^2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos hQ 2)).mp (Nat.lt_succ_self _)
  exact zero_after_linear_floor E B C 25 (Q^2) hmono
    ((Nat.mul_le_mul_left 25 (hmiddle.trans_eq (Nat.add_comm _ _))).trans_lt hCQ) hfloor

theorem zero_after_shifted_cubic_floor (E : ℕ → ℕ) (U K Q R : ℕ)
    (hQ : 0 < Q) (hR : 0 < R) (hmono : Antitone E)
    (hcube : ∀ i, (E i-3*U)^3 ≤ 32*K*U^2*(E i-E (i+1)))
    (hfloor : ∀ i, 0 < E i → Q^2 ≤ 25*(E i-E (i+1))) :
    E (32*K/R^2+1 + (25*((R+3)*U)/Q^2+1)) = 0 := by
  simpa only [Nat.add_mul] using
    zero_after_shifted_cubic_reserve E U (32*K) (3*U) Q R hQ hR hmono hcube hfloor

end GreedyShortcuts.FinitePotential
