import DirectedFlowCutGap.RationalLPCertificate
import DirectedFlowCutGap.CycleCardinalityLP

/-! A feasible table and an infeasibility certificate for its predecessor
check a proposed exact rational directed-cycle factor. -/
namespace DirectedFlowCutGap.CycleFactorCertificate

open scoped NNReal NNRat
open RationalLPCertificate
open CycleCardinalityLP (shortRows dimension admits admits_iff)
open UniformCycleEdgeFactor (cycle arc)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalWeightedCycleWire (ordered ordered_graph arcWeights)

def check {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (k : ℕ) (x : Fin (dimension n) → ℚ)
    (preceding : Option (Fin (shortRows q (k-1)).length → ℚ)) : Bool :=
  primal (shortRows q k) x &&
    (if k = 0 then true else preceding.elim false (dual (shortRows q (k-1))))

theorem check_exact {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) (recognized : ordered A = true)
    {k : ℕ} {x : Fin (dimension n) → ℚ}
    {preceding : Option (Fin (shortRows (arcWeights w) (k-1)).length → ℚ)}
    (accepted : check (arcWeights w) k x preceding = true) :
    k = RationalInstanceEdgeFactor.least A w := by
  let q := arcWeights w
  have agrees (i : Fin n) : (q i : ℝ≥0) = weights w (arc i) := rfl
  have exactTest (a : ℕ) : admits q a = true ↔ HasEdgeRoundingFactor (graph A) (weights w) (a : ℝ) := by
    rw [ordered_graph recognized]
    exact admits_iff q _ agrees a
  obtain ⟨candidate,lower⟩ := Bool.and_eq_true_iff.mp accepted
  have feasible : admits q k = true := by
    unfold admits
    rw [RationalFeasibilityPruned.feasible_eq]
    exact primal_accepts (shortRows q k) x candidate
  have hasFactor := (exactTest k).mp feasible
  have atMost := RationalInstanceEdgeFactor.least_le_of_factor A w k hasFactor
  apply le_antisymm _ atMost
  by_cases isZero : k = 0
  · omega
  · by_contra! smaller
    have below : RationalInstanceEdgeFactor.least A w ≤ k-1 := by omega
    have also : HasEdgeRoundingFactor (graph A) (weights w) ((k-1 : ℕ) : ℝ) :=
      WeakDecomposition.edge_factor_mono (RationalInstanceEdgeFactor.least_valid A w) (by exact_mod_cast below)
    have trueLower := (exactTest (k-1)).mpr also
    have equal : admits q (k-1) = false := by
      unfold admits
      rw [RationalFeasibilityPruned.feasible_eq]
      cases preceding with
      | none => simp [isZero] at lower
      | some cert =>
        have verified : dual (shortRows q (k-1)) cert = true := by simpa [isZero] using lower
        exact dual_rejects (shortRows q (k-1)) cert verified
    rw [equal] at trueLower
    contradiction

/-- Verify a supplied candidate on a recognized rational cycle. -/
def evaluate {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) (k : ℕ)
    (x : Fin (dimension n) → ℚ)
    (preceding : Option (Fin (shortRows (arcWeights w) (k-1)).length → ℚ)) : Option ℕ :=
  if ordered A && check (arcWeights w) k x preceding then some k else none

theorem evaluate_sound {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) {k result : ℕ}
    {x : Fin (dimension n) → ℚ}
    {preceding : Option (Fin (shortRows (arcWeights w) (k-1)).length → ℚ)}
    (found : evaluate A w k x preceding = some result) :
    result = RationalInstanceEdgeFactor.least A w := by
  unfold evaluate at found
  split at found
  · rename_i accepted
    obtain ⟨recognized,certified⟩ := Bool.and_eq_true_iff.mp accepted
    exact (Option.some.inj found).symm.trans (check_exact A w recognized certified)
  · contradiction

end DirectedFlowCutGap.CycleFactorCertificate
