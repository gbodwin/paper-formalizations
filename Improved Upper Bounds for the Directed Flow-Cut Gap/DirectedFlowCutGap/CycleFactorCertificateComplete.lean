import DirectedFlowCutGap.CycleFactorCertificate
import DirectedFlowCutGap.RationalLPDualComplete

/-! The exact cycle factor always has supplied certificates accepted by
the algebraic checker. -/
namespace DirectedFlowCutGap.CycleFactorCertificateComplete

open scoped NNReal NNRat
open CycleCardinalityLP (shortRows dimension admits admits_iff)
open RationalLPCertificate
open RationalFourierMotzkin (solve)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalWeightedCycleWire (ordered ordered_graph arcWeights)
open UniformCycleEdgeFactor (arc)

theorem exists_accepted {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) (recognized : ordered A = true) :
    let k := RationalInstanceEdgeFactor.least A w
    ∃ (x : Fin (dimension n) → ℚ)
      (preceding : Option (Fin (shortRows (arcWeights w) (k-1)).length → ℚ)),
      CycleFactorCertificate.evaluate A w k x preceding = some k := by
  let q := arcWeights w
  let k := RationalInstanceEdgeFactor.least A w
  have agrees (i : Fin n) : (q i : ℝ≥0) = weights w (arc i) := rfl
  have exactTest (a : ℕ) :
      (solve (dimension n) (shortRows q a)).isSome = true ↔
        HasEdgeRoundingFactor (graph A) (weights w) (a : ℝ) := by
    rw [← RationalFeasibilityPruned.feasible_eq,ordered_graph recognized]
    exact admits_iff q _ agrees a
  have accepted := (exactTest k).mpr (RationalInstanceEdgeFactor.least_valid A w)
  obtain ⟨x,solution⟩ := Option.isSome_iff_exists.mp accepted
  have validPrimal : primal (shortRows q k) x = true :=
    (primal_iff _ _).mpr (RationalFourierMotzkin.solve_sound _ _ solution)
  by_cases zero : k = 0
  · have certified : CycleFactorCertificate.check q k x none = true := by
      rw [CycleFactorCertificate.check,validPrimal,ite_eq_left zero]
      rfl
    refine ⟨x,none,?_⟩
    change (if ordered A && CycleFactorCertificate.check q k x none then some k else none) = some k
    simp [recognized,certified]
  · have failed : solve (dimension n) (shortRows q (k-1)) = none := by
      cases target : solve (dimension n) (shortRows q (k-1)) with
      | none => rfl
      | some y =>
        have success : (solve (dimension n) (shortRows q (k-1))).isSome = true := by simp [target]
        have smaller := RationalInstanceEdgeFactor.least_le_of_factor A w (k-1) ((exactTest (k-1)).mp success)
        change k ≤ k-1 at smaller
        omega
    obtain ⟨predecessor,validDual⟩ := RationalLPDualComplete.dual_complete _ failed
    have certified : CycleFactorCertificate.check q k x (some predecessor) = true := by
      simp [CycleFactorCertificate.check,validPrimal,validDual,zero]
    refine ⟨x,some predecessor,?_⟩
    change (if ordered A && CycleFactorCertificate.check q k x (some predecessor) then some k else none) = some k
    simp [recognized,certified]

end DirectedFlowCutGap.CycleFactorCertificateComplete
