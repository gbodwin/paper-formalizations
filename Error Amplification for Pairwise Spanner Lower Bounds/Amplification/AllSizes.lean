import Amplification.Line
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section

lemma monomial (D t k : ℕ) :
    (D*t^k)^(k+1) = D*(D*t^(k+1))^k := by
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm k (k+1),pow_succ' D,mul_assoc]

lemma choose_scale {C D N k : ℕ} (hc : 0 < C) (hd : 0 < D) (hk : 0 < k)
    (big : C*D ≤ N) :
    ∃ t : ℕ, 0 < t ∧ C*(D*t^k) ≤ N ∧ N ≤ C*2^k*(D*t^k) := by
  have ex : ∃ s : ℕ, N < C*(D*(s+1)^k) := by
    refine ⟨N,?_⟩
    have h : N+1 ≤ (N+1)^k := by simpa using Nat.pow_le_pow_right (Nat.succ_pos N) hk
    exact h.trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_left _ hc))
  let t := Nat.find ex
  have hl : N < C*(D*(t+1)^k) := Nat.find_spec ex
  have ht : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_add,one_pow,mul_one] at hl
    omega
  have hu := Nat.find_min ex (show t-1 < t by omega)
  rw [Nat.sub_add_cancel ht] at hu
  refine ⟨t,ht,le_of_not_gt hu,hl.le.trans ?_⟩
  apply (Nat.mul_le_mul_left C (Nat.mul_le_mul_left D
    (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) k))).trans
  exact le_of_eq (by rw [mul_pow]; ring)

/-- Proposition 1.1 for every exact order and every nonvacuous threshold.
Both estimates are in integer powers, with constants depending only on k. -/
theorem all_sizes {k D N : ℕ} (hk : 0 < k) (hd : 0 < D) (hn : D < N) :
    ∃ F : SimpleGraph (Fin N),
      D*F.edgeFinset.card^k ≤ (constant k)^k*N^(k+1) ∧
      ∀ H, LongSpans F H D (2*k-1) →
        N^(k+1) ≤ (constant k*2^k)^(k+1) * (D*H.edgeFinset.card^k) := by
  have hc : 0 < constant k := by unfold constant factor; positivity
  by_cases big : constant k*D ≤ N
  · obtain ⟨t,ht,h₁,h₂⟩ := choose_scale hc hd hk big
    obtain ⟨W,inst,G,lo,hi,e,lb⟩ := family hk hd t ht
    obtain ⟨F,he,hF⟩ := pad G (hi.trans h₁) lb
    refine ⟨F,?_,?_⟩
    · rw [he]
      apply (Nat.mul_le_mul_left D (Nat.pow_le_pow_left e k)).trans
      rw [mul_pow,mul_left_comm D,← monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lo.trans (hi.trans h₁)) _)
    intro H hH
    apply (Nat.pow_le_pow_left h₂ (k+1)).trans
    rw [mul_pow,monomial D t k]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hF H hH) _))
  · refine ⟨line N,?_,?_⟩
    · apply (Nat.mul_le_mul hn.le (Nat.pow_le_pow_left (line_upper N) k)).trans
      rw [← pow_succ']
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hc)
    intro H hH
    have he := line_forced hn hH
    have hs : N ≤ 2*H.edgeFinset.card := by omega
    have pos : 0 < constant k*2^k := Nat.mul_pos hc (Nat.pow_pos (by decide))
    rw [pow_succ' N]
    apply (Nat.mul_le_mul (le_of_not_ge big) (Nat.pow_le_pow_left hs k)).trans
    rw [mul_pow]
    calc
      _ = (constant k*2^k) * (D*H.edgeFinset.card^k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by
        simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ k+1 by omega))
end
end Amplification.Threshold
