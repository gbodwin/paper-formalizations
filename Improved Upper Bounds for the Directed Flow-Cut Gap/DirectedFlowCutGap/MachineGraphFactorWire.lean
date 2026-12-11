import DirectedFlowCutGap.MachineGraphFactorSearch
import DirectedFlowCutGap.MeasuredRescaleWire

/-! The graph-only source entry checks the original encoding, then derives
the support, endpoint cap, demands, and cut inventory internally. -/
namespace DirectedFlowCutGap.MachineGraphFactorWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalInstanceEdgeFactor (least supportDimension)
open MeasuredFallbackFactorSearch (Result)

def run (source : Bits) : Option Result :=
  (MeasuredRescaleWire.unpack source).map fun ⟨_,A,w⟩ => MachineGraphFactorSearch.run A w

theorem run_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    run source = none := by simp [run,invalid]

theorem run_sound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ∃ result, run source = some result ∧ result.factor = least A w ∧
      result.trialWork ≤ MachineGraphFactorSearch.trialBudget A w (source.length+1) ((source.length+1)^2) ∧
      result.setup ≤ (MeasuredFallbackFactorSearch.runWithBinarySearch A w).setup+
        AddressedBisectionScheduler.searchWordsBudget (source.length+1) := by
  obtain ⟨dimensions,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
  have coordinates : supportDimension A w ≤ n*n := by
    rw [RationalInstanceEdgeFactor.supportDimension_eq]
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun e : Edge n => 0 < RationalEdgeDecomposition.originalWeight A w e)
  have indexSize : (supportDimension A w).size ≤ (source.length+1)^2 := by
    refine (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (coordinates.trans ?_)
    calc
      n*n ≤ (source.length+1)*(source.length+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (source.length+1)^2 := (pow_two _).symm
  refine ⟨MachineGraphFactorSearch.run A w,by simp only [run,parsed,Option.map_some],
    MachineGraphFactorSearch.run_exact A w,?_,?_⟩
  · exact MachineGraphFactorSearch.run_trial_paid A w (by omega) (by omega) indexSize
      (fun e => BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (by omega))
  · exact MachineGraphFactorSearch.run_setup_paid A w (by omega) (by omega) indexSize
      (fun e => BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (by omega))

end DirectedFlowCutGap.MachineGraphFactorWire
