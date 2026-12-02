import DirectedFlowCutGap.BinaryFamilyMap
import DirectedFlowCutGap.MeasuredResidualLift
import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Draw from the compact residual family and merge the paid arcs
only if an actual member is selected. -/
namespace DirectedFlowCutGap.MeasuredResidualSelection

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open MeasuredCommonArcs (maskSupport)
open MeasuredResidualLift (lift lift_value lift_paid)
open BinaryFamilySampler (choose choose_map choose_binary choose_supported)

private def merge {n : Nat} (paid : Adjacency n) : Draw n → Draw n × Nat
  | none => (none, 4)
  | some ((none, fee), rest) => (some ((none, fee), rest), 4)
  | some ((some selected, fee), rest) =>
      let output := lift paid selected
      (some ((some output.1, fee), rest), output.2 + 8)

private theorem merge_value {n : Nat} (paid : Adjacency n) (draw : Draw n) :
    (merge paid draw).1 =
      draw.map (fun (result, rest) => ((result.1.map (· ∪ maskSupport paid), result.2), rest)) := by
  cases draw with
  | none => rfl
  | some found =>
    obtain ⟨⟨result, fee⟩, rest⟩ := found
    cases result with
    | none => rfl
    | some cut => simp only [merge, Option.map_some, lift_value]

def draw {n : Nat} (paid : Adjacency n) (family : List (Finset (Edge n))) (trials : Nat) (tape : Bits) :
    Draw n × Nat :=
  let selected := MeasuredFamilySampler.draw family trials tape
  let output := merge paid selected.1
  (output.1, selected.2 + output.2)

theorem draw_value {n : Nat} (paid : Adjacency n) (family : List (Finset (Edge n)))
    (trials : Nat) (tape : Bits) :
    (draw paid family trials tape).1 =
      EncodedSolverBits.run (choose (family.map (· ∪ maskSupport paid)) trials) tape := by
  simp only [draw, merge_value, MeasuredFamilySampler.draw_eq, choose_map, EncodedSolverBits.run_map]

def budget (n horizon trials : Nat) : Nat :=
  BinaryFamilySampler.budget horizon trials + BinaryFamilySampler.listCharge horizon +
    MeasuredResidualLift.budget n + 8

theorem draw_paid {n : Nat} (paid : Adjacency n) (family : List (Finset (Edge n)))
    (trials : Nat) (tape : Bits) (shape : ∀ cut ∈ family, cut.card ≤ 1) :
    (draw paid family trials tape).2 ≤ budget n family.length trials := by
  let reached := MeasuredFamilySampler.draw family trials tape
  have recorded := MeasuredFamilySampler.draw_paid family trials tape
  have mergePaid : (merge paid reached.1).2 ≤ MeasuredResidualLift.budget n + 8 := by
    cases found : reached.1 with
    | none =>
        simp only [merge]
        omega
    | some result =>
        obtain ⟨⟨item, fee⟩, rest⟩ := result
        cases item with
        | none =>
            simp only [merge]
            omega
        | some cut =>
            have checked : EncodedSolverBits.run (choose family trials) tape =
                some ((some cut, fee), rest) :=
              (MeasuredFamilySampler.draw_eq family trials tape).symm.trans found
            have supported := EncodedSolverBits.run_support (choose_binary family trials) checked
            have member := (choose_supported family trials supported).1 cut (by simp)
            simpa only [merge, Nat.add_le_add_iff_right] using lift_paid paid cut (shape cut member)
  change reached.2 + (merge paid reached.1).2 ≤ budget n family.length trials
  exact (Nat.add_le_add recorded mergePaid).trans_eq (by unfold budget; omega)

end DirectedFlowCutGap.MeasuredResidualSelection
