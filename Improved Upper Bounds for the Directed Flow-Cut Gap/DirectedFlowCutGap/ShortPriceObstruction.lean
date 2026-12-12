import DirectedFlowCutGap.AllowedPricePlay

/-! Every integer strictly below the reported level admits a separating
price vector. Its inequality ranges over all allowed cuts. -/
namespace DirectedFlowCutGap.ShortPriceObstruction
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (Good)
open RationalExactEdgeOracle (Edge)
open ShortFamilyBenchmark (target test Meets test_valid initial initial_meets)
open ShortListTrial (run trial passes_iff best)
open ShortListPlay (Allowed)
open AllowedPriceLaw (Feasible)
variable {n : ℕ}

theorem succeeds {A : Adjacency n} {w : Weights n} {x : Edge n → ℚ≥0} {T : ℕ}
    (size : n ≤ T) (pos : 0 < T) (h : Feasible (Good A w) x T) :
    ∃ L, run A w x T = some L := by
  have card : Fintype.card (Edge n) ≤ T*T := by
    simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul size size
  obtain ⟨valid,bound⟩ := AllowedPricePlay.play_spec pos h card _ (best A w x T)
  have ok := (passes_iff A w x _).mpr ⟨fun X listed => (valid X listed).1,bound⟩
  rw [run,RationalClippedThresholdDistance.thresholdDemands_eq,trial]
  exact ⟨_,ite_eq_left ok⟩

theorem level_le {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (h : Feasible (Good A w) (target A w a) T) :
    (ShortFamilySearch.run A w T).level ≤ a := by
  have miss (k : ℕ) (failed : test A w T k = none) : k < a := by
    by_contra! larger
    have affordable : Feasible (Good A w) (target A w k) T :=
      AllowedPriceLaw.mono h (fun e => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr larger) zero_le)
    obtain ⟨L,hit⟩ := succeeds size pos affordable
    change run A w (target A w k) T = none at failed
    rw [failed] at hit
    contradiction
  exact (OneSidedBisection.spec (test A w T) (Meets A w T) (test_valid A w T) a
    miss n.size 0 n [initial A w] (Nat.zero_le _) (Nat.zero_le _)
    (by simpa using Nat.lt_size_self n) (initial_meets A w T)).1

theorem separates {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (below : a < (ShortFamilySearch.run A w T).level) :
    ∃ c : Edge n → ℝ, (∀ e, 0 ≤ c e) ∧
      ∀ X, Allowed (Good A w) (target A w a) T X →
        mwPotential (fun e => (target A w a e : ℝ)) c < ∑ e ∈ X, c e := by
  have impossible : ¬ Feasible (Good A w) (target A w a) T :=
    fun h => below.not_ge (level_le size pos h)
  unfold Feasible at impossible
  push Not at impossible
  exact impossible

end DirectedFlowCutGap.ShortPriceObstruction
