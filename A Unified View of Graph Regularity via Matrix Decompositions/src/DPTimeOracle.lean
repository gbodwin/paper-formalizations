import DPTimeLoops
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast Algorithmic.Quad Algorithmic.Arithmetic Calibrated

variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ ε : ℝ} {Q Q' : Mat V → Cut V} {κ : ℕ}

theorem short_agree (ha : RatVec A) (ht : τ ∈ R) (eq : Agree Q Q') :
    shortLengths A τ Q κ = shortLengths A τ Q' κ := by
  have te (r) : times A τ Q (certificate Q κ) r = times A τ Q' (certificate Q' κ) r := by
    ext t
    obtain ⟨ok,same⟩ := trials_eq ha ht (outer A τ Q (certificate Q κ) r t)
      (state_prob A τ Q (certificate Q κ) r t) eq r
    simp only [times,mem_filter]
    dsimp only [passed]
    rw [← states_eq (κ := κ) ha ht eq,← same,eq _ (Arithmetic.residual ha ok)]
  ext r
  simp only [shortLengths,mem_filter,te]

omit [Nonempty V] in
theorem none_iff : initial A τ Q κ = none ↔ ¬(shortLengths A τ Q κ).Nonempty := by
  unfold initial
  dsimp only
  split <;> simp_all

theorem initial_agree (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ) (eq : Agree Q Q') :
    initial A τ Q κ = initial A τ Q' κ := by
  have hn : initial A τ Q κ = none ↔ initial A τ Q' κ = none := by
    rw [none_iff,none_iff,short_agree ha ht eq]
  have h := fast_record A τ Q κ hp
  have g := fast_record A τ Q' κ hp
  cases e : initial A τ Q κ with
  | none => exact (hn.mp e).symm
  | some D =>
    cases f : initial A τ Q' κ with
    | none => rw [hn.mpr f] at e; contradiction
    | some D' =>
      rw [e] at h
      rw [f] at g
      rw [h.1,g.1,invariant ha ht eq]

theorem run_agree (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ) (eq : Agree Q Q') :
    Fast.run A τ Q κ = Fast.run A τ Q' κ := by
  rw [← evaluate_eq,← evaluate_eq,initial_agree ha ht hp eq]

omit [Nonempty V] in
theorem tol_rat (ha : RatVec A) (he : ε ∈ R) :
    tol κ ε (m A) ∈ R := by
  have hm : m A ∈ R := R.div_mem (R.sum_mem (fun p _ => ha p)) (by simp)
  exact R.div_mem (R.mul_mem he hm) (R.mul_mem (by simp)
    (R.add_mem (R.mul_mem (by simp) (rc _)) R.one_mem))

theorem loop_agree (ha : RatVec A) (he : ε ∈ R) (hp : 0 < ε) (eq : Agree Q Q') :
    evaluateLoops A Q κ ε = evaluateLoops A Q' κ ε := by
  unfold evaluateLoops
  split
  · rename_i h
    have ht : 0 < tol κ (ε/2) (m A) := by
      have hm := h.1
      unfold tol
      positivity
    rw [initial_agree ha (tol_rat ha (R.div_mem he (by simp))) ht eq]
  · rfl

omit [Fintype V] [Nonempty V] in
theorem binary_rat (bin : Loops.Binary A) : RatVec A := by
  intro i
  rcases bin.2 i with h|h <;> simp [h]

end GraphRegularity.DPTime
