import DirectedFlowCutGap.CompactWeakComponentFactor
import DirectedFlowCutGap.RankedInstanceEdgeFactor
import DirectedFlowCutGap.MeasuredComputedPotentialWire
import DirectedFlowCutGap.MeasuredRawFactorSearch
import DirectedFlowCutGap.UniformCycleOrbitFactor

/-! Use exact certificates inside each compact weak component before
entering the general decision-only oracle. -/
namespace DirectedFlowCutGap.CertifiedCompactFactorSearch

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalInstanceEdgeFactor (least emptyCutAccepted emptyCutAccepted_zero endpointCap)

inductive Route where
  | endpoint
  | ranked
  | potential
  | general
  | cycle
  deriving BEq, Repr

structure Result where
  factor : ℕ
  route : Route
  calls : ℕ

private def zeroOrOne {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  if emptyCutAccepted A w then 0 else 1

private theorem zeroOrOne_exact {n : ℕ} (A : Adjacency n) (w : Weights n) (upper : least A w ≤ 1) :
    zeroOrOne A w = least A w := by
  by_cases empty : emptyCutAccepted A w = true
  · simpa only [zeroOrOne,empty,ite_true] using ((emptyCutAccepted_zero A w).mp empty).symm
  · simp only [zeroOrOne,empty]
    exact le_antisymm (Nat.one_le_iff_ne_zero.mpr fun zero => empty ((emptyCutAccepted_zero A w).mpr zero)) upper

private def general {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let measured := MeasuredRawFactorSearch.runWithStoredCap MeasuredRawFactorSearch.decisionOnly A w
  ⟨measured.factor,.general,measured.calls⟩

private theorem general_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (general A w).factor = least A w :=
  MeasuredRawFactorSearch.runWithStoredCap_factor_exact MeasuredRawFactorSearch.decisionOnly A w

private def localFactorUsing {n : ℕ} (fallback : Adjacency n → Weights n → Result)
    (A : Adjacency n) (w : Weights n) : Result :=
  if endpointCap A w ≤ 2 then
    ⟨zeroOrOne A w,.endpoint,0⟩
  else if RationalRankedEdgeOracle.recognizes A w then
    ⟨zeroOrOne A w,.ranked,0⟩
  else
    match (MeasuredComputedPotentialWire.factorWithCachedPaths A w).1 with
    | some factor => ⟨factor,.potential,0⟩
    | none => fallback A w

private theorem localFactorUsing_exact {n : ℕ} (fallback : Adjacency n → Weights n → Result)
    (A : Adjacency n) (w : Weights n) (fallbackExact : (fallback A w).factor = least A w) :
    (localFactorUsing fallback A w).factor = least A w := by
  unfold localFactorUsing
  split
  · rename_i small
    exact zeroOrOne_exact A w (RationalInstanceEdgeFactor.least_le_one_of_endpointCap_le_two A w small)
  · split
    · rename_i ranked
      exact zeroOrOne_exact A w (RankedInstanceEdgeFactor.least_le_one A w ranked)
    · split
      · rename_i certified
        rw [MeasuredComputedPotentialWire.factorWithCachedPaths_value] at certified
        exact RationalComputedPotential.exactFactor_spec certified
      · exact fallbackExact

def localFactor {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  localFactorUsing general A w

theorem localFactor_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (localFactor A w).factor = least A w :=
  localFactorUsing_exact general A w (general_exact A w)

private def cycleOrGeneral {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  if UniformCycleOrbitFactor.recognizes n A w then ⟨2,.cycle,0⟩ else general A w

def localFactorWithUniformCycle {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  localFactorUsing cycleOrGeneral A w

theorem localFactorWithUniformCycle_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (localFactorWithUniformCycle A w).factor = least A w := by
  apply localFactorUsing_exact
  unfold cycleOrGeneral
  split
  · rename_i cycle
    exact (UniformCycleOrbitFactor.recognizes_factor A w cycle).symm
  · exact general_exact A w

theorem localFactor_potential {n : ℕ} (A : Adjacency n) (w : Weights n)
    (large : 2 < endpointCap A w) (unranked : RationalRankedEdgeOracle.recognizes A w = false)
    (certified : RationalComputedPotential.Conservative A w) :
    (localFactor A w).route = .potential ∧ (localFactor A w).calls = 0 := by
  simp only [localFactor,localFactorUsing,not_le_of_gt large,ite_false,unranked,Bool.false_eq_true,
    MeasuredComputedPotentialWire.factorWithCachedPaths_value,RationalComputedPotential.exactFactor_complete certified,and_self]

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  CompactWeakComponentFactor.evaluateUsing (fun localA localW => (localFactor localA localW).factor) A w

theorem evaluate_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate A w = least A w :=
  CompactWeakComponentFactor.evaluateUsing_factor _ localFactor_exact A w

def evaluateWithUniformCycles {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  CompactWeakComponentFactor.evaluateUsing (fun localA localW => (localFactorWithUniformCycle localA localW).factor)
    A w

theorem evaluateWithUniformCycles_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluateWithUniformCycles A w = least A w :=
  CompactWeakComponentFactor.evaluateUsing_factor _ localFactorWithUniformCycle_exact A w

end DirectedFlowCutGap.CertifiedCompactFactorSearch
