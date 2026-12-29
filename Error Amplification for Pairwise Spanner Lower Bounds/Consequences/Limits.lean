import Consequences.Long
import Geometry.Applications
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section

/-- Translate the amplification index to the actual additive allowance. -/
theorem allowance (r : ℕ) {B : ℝ} (hb : 0 < B) :
    let k := r/2+1
    ∃ A : ℝ, 0 < A ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → A < (N : ℝ)^2 →
      1 ≤ X → X ≤ N^2 → A*(N : ℝ)^(k+1) < (X : ℝ)^(k+3) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P r → B*N < (H.edgeFinset.card : ℝ) := by
  intro k
  obtain ⟨A,ha,all⟩ := Geometry.barrier (show 0 < k from Nat.succ_pos _) B hb
  refine ⟨A,ha,?_⟩
  intro N X n a x cap b
  obtain ⟨G,P,p,lo⟩ := all N X n a x cap b
  refine ⟨G,P,p,fun H sp => lo H ⟨sp.1,?_⟩⟩
  exact fun q hq => (sp.2 q hq).trans (add_le_add_right
    (ENat.natCast_le_natCast.mpr (show r ≤ 2*k-1 by unfold k; omega)) _)

/-- Even restricting the cited linear exact upper bound to powers (t⁶,t³)
rules out uniform sharpness of n p^(1/3) across the whole lower piece. -/
theorem small_obstruction (C d : ℕ)
    (externalBound : ∀ t : ℕ, d ≤ t → ∀ (G : SimpleGraph (Fin (t^6)))
        (P : Finset (Fin (t^6) × Fin (t^6))), P.card = t^3 →
          ∃ H, Spans G H P 0 ∧ H.edgeFinset.card ≤ C*t^6)
    (B n₀ : ℕ) :
    ∃ t : ℕ, n₀ ≤ t ∧ 1 ≤ t ∧ (t^3)^2 ≤ (t^6)^3 ∧
      ∀ (G : SimpleGraph (Fin (t^6))) (P : Finset (Fin (t^6) × Fin (t^6))),
        P.card = t^3 → ∃ H, Spans G H P 2 ∧ B*H.edgeFinset.card < t^6*t := by
  let t := n₀+d+B*C+1
  have hp : 0 < t := Nat.succ_pos _
  refine ⟨t,by unfold t; omega,hp,?_,?_⟩
  · rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  intro G P h
  obtain ⟨H,sp,up⟩ := externalBound t (by unfold t; omega) G P h
  refine ⟨H,⟨sp.1,fun p hm => (sp.2 p hm).trans (by simp)⟩,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left B up)
  rw [← mul_assoc,mul_comm (t^6)]
  exact Nat.mul_lt_mul_of_pos_right (by unfold t; omega) (Nat.pow_pos hp)

end
end Consequences
