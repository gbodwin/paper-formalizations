import DirectedFlowCutGap.BinaryVertexReductionArithmetic
import DirectedFlowCutGap.MeasuredCostReplica

/-! Use the measured parallel replica in the positive-objective reduction
and retain the original reduction result and arithmetic fee. -/
namespace DirectedFlowCutGap.MeasuredVertexReplicaReduction

open EncodedUnitCostReplication
open BinaryVertexReductionArithmetic (totals normalized ceilings zeroMask reduce)

def replicaCount {m : ℕ} : Input.Result m → ℕ
  | .zero _ _ => 0
  | .replicated _ counts _ _ => (cloneList counts).length

def reduceWithMeasuredReplica {m : ℕ} (D : Input m) : (Input.Result m × ℕ) × ℕ :=
  let agg := totals D
  let word := BinaryNaturalView.encode agg.1.objective.num
  let test := BinaryArithmetic.isZero word.1
  let setup := agg.2+word.2+test.2+8
  if test.1 then
    let masks := zeroMask D
    ((.zero masks.1 (agg.1.work+40*m+20),setup+masks.2),0)
  else
    let qs := normalized D agg.1
    let count := ceilings qs.1
    let out := MeasuredCostReplica.build D count.1
    ((.replicated qs.1 count.1 out.1 (agg.1.work+out.1.work+60*m+40),setup+qs.2+count.2),out.2)

theorem reduceWithMeasuredReplica_charge {m B : ℕ} (D : Input m) (vertices : m ≤ B)
    (clones : replicaCount (reduce D).1 ≤ B) :
    ∃ fee ≤ MeasuredCostReplica.budget B, reduceWithMeasuredReplica D=(reduce D,fee) := by
  unfold reduceWithMeasuredReplica reduce
  dsimp only
  split
  next passed => exact ⟨0,Nat.zero_le _,rfl⟩
  next failed =>
    let qs := normalized D (totals D).1
    let count := (ceilings qs.1).1
    have expansion : (cloneList count).length ≤ B := by
      unfold reduce at clones
      dsimp only at clones
      rw [ite_eq_right failed] at clones
      exact clones
    refine ⟨(MeasuredCostReplica.build D count).2,MeasuredCostReplica.build_paid D count vertices expansion,?_⟩
    simp only [MeasuredCostReplica.build_value]
    rfl

end DirectedFlowCutGap.MeasuredVertexReplicaReduction
