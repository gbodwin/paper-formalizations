import Switch.Dense
namespace VeryFaulty.Unit.Switch
set_option exponentiation.threshold 5000000
set_option maxHeartbeats 900000
/-- The terminal orders and additive increment have the *same* positive
delta 1/90000. The graph for every sufficiently large index has the exact
counts displayed here. No restriction is placed on the deletion pattern. -/
theorem lemmaB8 :
    ∃ n s t m g : ℕ → ℕ,
      (∀ b, ∃ a, ∀ i ≥ a, b ≤ n i) ∧
      Density.NearFull n (fun i => s i * t i) m ∧
      ∃ a, ∀ i ≥ a, 1 < n i ∧
        g i ^ 90000 = n i ∧ (s i * g i)^2 = n i ∧ (t i * g i)^3 = n i ^ 2 ∧
        m i ≤ s i * t i ∧ n i ^ 22 ≤ m i ^ 20 ∧
        Realizes (n i) (s i) (t i) (m i) (g i) := by
  refine ⟨fun i => scale i ^ 180000, fun i => scale i ^ 89998, fun i => scale i ^ 119998,
    pairs, fun i => scale i ^ 2,?_,near,?_⟩
  · intro b
    refine ⟨max b 4,fun i hi => ?_⟩
    exact (le_trans (by omega : b ≤ i) (params (show 4 ≤ i by omega)).2.2.1).trans
      (Nat.le_pow (by decide))
  obtain ⟨k,hk⟩ := near 20 (by decide)
  refine ⟨max k (2^712),fun i hi => ?_⟩
  obtain ⟨_,b,c,_⟩ := params (show 4 ≤ i by omega)
  have hp : 1 < scale i := by omega
  have pos : 0 < scale i ^ 180000 := by positivity
  dsimp only
  refine ⟨one_lt_pow₀ hp (by decide),by ring,by ring,by ring,?_,?_,realizeLarge (by omega)⟩
  · rw [identity (show 4 ≤ i by omega)]
    apply Nat.le_mul_of_pos_left
    have : 0 < side i := by omega
    unfold loss; positivity
  · apply Nat.le_of_mul_le_mul_left _ pos
    apply le_trans _ (hk i (by omega))
    dsimp only
    rw [← pow_add,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hp.le (by decide)
end VeryFaulty.Unit.Switch
