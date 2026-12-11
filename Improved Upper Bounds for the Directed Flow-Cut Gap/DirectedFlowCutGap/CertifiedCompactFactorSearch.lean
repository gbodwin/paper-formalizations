import DirectedFlowCutGap.CompactWeakComponentFactor
import DirectedFlowCutGap.RankedInstanceEdgeFactor
import DirectedFlowCutGap.MeasuredComputedPotentialWire
import DirectedFlowCutGap.MeasuredRawFactorSearch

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

def localFactor {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  if endpointCap A w ≤ 2 then
    ⟨zeroOrOne A w,.endpoint,0⟩
  else if RationalRankedEdgeOracle.recognizes A w then
    ⟨zeroOrOne A w,.ranked,0⟩
  else
    match (MeasuredComputedPotentialWire.factorWithCachedPaths A w).1 with
    | some factor => ⟨factor,.potential,0⟩
    | none =>
      let measured := MeasuredRawFactorSearch.runWithStoredCap MeasuredRawFactorSearch.decisionOnly A w
      ⟨measured.factor,.general,measured.calls⟩

theorem localFactor_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (localFactor A w).factor = least A w := by
  unfold localFactor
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
      · exact MeasuredRawFactorSearch.runWithStoredCap_factor_exact MeasuredRawFactorSearch.decisionOnly A w

theorem localFactor_potential {n : ℕ} (A : Adjacency n) (w : Weights n)
    (large : 2 < endpointCap A w) (unranked : RationalRankedEdgeOracle.recognizes A w = false)
    (certified : RationalComputedPotential.Conservative A w) :
    (localFactor A w).route = .potential ∧ (localFactor A w).calls = 0 := by
  simp only [localFactor,not_le_of_gt large,ite_false,unranked,Bool.false_eq_true,
    MeasuredComputedPotentialWire.factorWithCachedPaths_value,RationalComputedPotential.exactFactor_complete certified,and_self]

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  CompactWeakComponentFactor.evaluateUsing (fun localA localW => (localFactor localA localW).factor) A w

theorem evaluate_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate A w = least A w :=
  CompactWeakComponentFactor.evaluateUsing_factor _ localFactor_exact A w

end DirectedFlowCutGap.CertifiedCompactFactorSearch
