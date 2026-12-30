import OnlineReachabilityPreservers.AssignmentNativeIndexQuota

/-! Identify q* in the proof of Theorem 16 and check its stated range. -/

namespace OnlineReachabilityPreservers.NativeIndexQuota

/-- The last quota is the largest quota actually used, including short streams. -/
theorem greatest {base p : ℕ} (pos : 0 < base) (live : 0 < p) :
    IsGreatest {q | ∃ i < p, answer base i = q} (answer base (p-1)) := by
  refine ⟨⟨p-1,by omega,rfl⟩,?_⟩
  rintro q ⟨i,small,rfl⟩
  exact Nat.mul_le_mul_left base (Nat.pow_le_pow_right (by decide)
    (indexLevel_mono pos (show i ≤ p-1 by omega)))

/-- Exact domain of the printed q* ≤ 2p inequality, and the correction elsewhere. -/
theorem range_iff {base p : ℕ} (pos : 0 < base) (live : 0 < p) :
    let largest := answer base (p-1)
    p ≤ largest ∧ (largest ≤ 2*p ↔ base ≤ 2*p) ∧ (p ≤ base → largest = base) := by
  have cover := indexLevel_covers pos (p-1)
  have lower : base ≤ answer base (p-1) := by
    unfold answer dyadicQuota
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have upper : answer base (p-1) ≤ max base (2*p) := finalQuota_le pos live
  rw [Nat.sub_add_cancel live] at cover
  refine ⟨cover,⟨lower.trans,fun h => upper.trans (max_le h le_rfl)⟩,?_⟩
  intro small
  have first : indexLevel base (p-1) ≤ 0 := by
    apply indexLevel_le_of_cover pos
    simpa [dyadicQuota,Nat.sub_add_cancel live] using small
  simp [answer,Nat.eq_zero_of_le_zero first,dyadicQuota]

/-- The smallest positive request count and smallest failing positive integer base. -/
theorem short_stream : answer 3 0 = 3 ∧ ¬ answer 3 0 ≤ 2*1 := by
  have h := range_iff (base := 3) (p := 1) (by decide) (by decide)
  exact ⟨h.2.2 (by decide),fun le => (by decide : ¬3 ≤ 2*1) (h.2.1.mp le)⟩

end OnlineReachabilityPreservers.NativeIndexQuota
