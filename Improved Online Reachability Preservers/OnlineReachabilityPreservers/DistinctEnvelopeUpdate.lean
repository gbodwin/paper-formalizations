import OnlineReachabilityPreservers.EnvelopeUpdate
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.LocalAverageCleaning

/-! The hypotheses of the two updates can be made on sets of paths
with exactly the indicated vertex and path counts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

universe u v

/-- The extremal estimate over distinct nonempty simple paths at
every feasible exact pair of budgets. The labels on the paths give
their arrival order. In the full case this order is irrelevant. -/
def DistinctFourEnvelope (half : Bool) (rate : ℝ → ℝ → ℝ) : Prop :=
  ∃ C ≥ 1, ∀ (n p : ℕ) (rows : Fin p → List (Fin n)), Function.Injective rows →
    (∀ i, rows i ≠ []) → (∀ i, (rows i).Nodup) → localOrderAdmissible half 4 rows →
    (∑ i, ((rows i).length : ℝ)) ≤ C * rate n p

/-- Repeated singletons and empty paths cost at most p. For a rate
monotone in p and including the additive p term, increasing the
coefficient by one suffices to cover arbitrary indexed systems. -/
theorem DistinctFourEnvelope.indexed {half : Bool} {rate : ℝ → ℝ → ℝ}
    (prior : DistinctFourEnvelope half rate)
    (mono : ∀ (n q p : ℕ), q ≤ p → rate n q ≤ rate n p)
    (linear : ∀ (n p : ℕ), (p : ℝ) ≤ rate n p) :
    ∃ C ≥ 1, ∀ (V : Type u) (I : Type v) [LinearOrder V] [LinearOrder I] [Fintype V] [Fintype I]
      (rows : I → List V), (∀ i, (rows i).Nodup) → localOrderAdmissible half 4 rows →
      (∑ i, ((rows i).length : ℝ)) ≤ C * rate (Fintype.card V) (Fintype.card I) := by
  obtain ⟨C, hC, input⟩ := prior
  refine ⟨C+1, by linarith, ?_⟩
  intro V I _ _ _ _ rows simple free
  let n := Fintype.card V
  let p := Fintype.card I
  obtain ⟨si, fr, mass, _⟩ := relabelListPathsFin_spec rows simple free
  obtain ⟨q, hq, kept, different, long, allowed, size⟩ :=
    distinctPaths_within_budget (by decide : 2 ≤ 4) half (relabelListPathsFin rows) si fr
  have live (i) : kept i ≠ [] := by
    intro eq
    have h := (long i).2
    simp [eq] at h
  have old := input n q kept different live (fun i => (long i).1) allowed
  rw [mass] at size
  calc
    _ ≤ (∑ i, ((kept i).length : ℝ)) + (p:ℝ) := by exact_mod_cast size
    _ ≤ C * rate n p + rate n p :=
      add_le_add (old.trans (mul_le_mul_of_nonneg_left (mono n q p hq) (zero_le_one.trans hC)))
        (linear n p)
    _ = _ := by rw [add_mul, one_mul]

/-- Lemma 37 with only the literal prior on distinct nonempty paths.
The conclusion even permits repetitions and arbitrary finite labels. -/
theorem lemma37_from_distinct {a b : ℝ} (ha : 8/11 - 1/1000 ≤ a) (ha' : a < 3/4)
    (hb : 2/3 ≤ b) (hb' : b ≤ 701/1000)
    (prior : DistinctFourEnvelope true (onlineRate a b)) :
    HalfFourEnvelope.{u,v} ((2+b)/(3+b)) (onlineExponentStep b) := by
  apply lemma37_unrestricted ha ha' hb hb'
  have mono (n q p : ℕ) (le : q ≤ p) : onlineRate a b n q ≤ onlineRate a b n p :=
    onlineRate_mono (by linarith) (by linarith) (by linarith) (by linarith)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (Nat.cast_le.mpr le)
  have linear (n p : ℕ) : (p:ℝ) ≤ onlineRate a b n p :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact prior.indexed mono linear

/-- The corrected Lemma 42 with the distinct nonempty input convention.
The path term at the new exponent has vertex power 1/(b+1). -/
theorem lemma42_from_distinct {b : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 3/4)
    (prior : DistinctFourEnvelope false (offlineRate b)) :
    FullFourEnvelope.{u,v} (offlineExponentStep b) := by
  apply lemma42_unrestricted lo hi
  have mono (n q p : ℕ) (le : q ≤ p) : offlineRate b n q ≤ offlineRate b n p :=
    offlineRate_mono (by linarith) (by linarith)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (Nat.cast_le.mpr le)
  have linear (n p : ℕ) : (p:ℝ) ≤ offlineRate b n p :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, bound⟩ := DistinctFourEnvelope.indexed.{u,v} prior mono linear
  refine ⟨C, hC, ?_⟩
  intro V I _ _ _ _ rows simple free
  rw [mul_comm]
  exact bound V I rows simple free

end OnlineReachabilityPreservers
