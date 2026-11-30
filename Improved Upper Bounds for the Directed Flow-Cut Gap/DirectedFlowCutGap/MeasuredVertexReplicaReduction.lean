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

abbrev ReplicaBuilder := ∀ {m : ℕ}, Input m → (counts : Vector ℕ m) → Replica counts × ℕ

def ReplicaBuilder.Sound (build : ReplicaBuilder) : Prop :=
  ∀ {m : ℕ} (D : Input m) (counts : Vector ℕ m), (build D counts).1=materialize D counts

def reduceUsing (build : ReplicaBuilder) {m : ℕ} (D : Input m) : (Input.Result m × ℕ) × ℕ :=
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
    let out := build D count.1
    ((.replicated qs.1 count.1 out.1 (agg.1.work+out.1.work+60*m+40),setup+qs.2+count.2),out.2)

theorem reduceUsing_charge (build : ReplicaBuilder) (sound : ReplicaBuilder.Sound build) {m B bound : ℕ}
    (D : Input m) (clones : replicaCount (reduce D).1 ≤ B)
    (buildPaid : ∀ k : Vector ℕ m, (cloneList k).length ≤ B → (build D k).2 ≤ bound) :
    ∃ fee ≤ bound, reduceUsing build D=(reduce D,fee) := by
  unfold reduceUsing reduce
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
    refine ⟨(build D count).2,buildPaid count expansion,?_⟩
    have value := sound D count
    simp only [show (build D (ceilings (normalized D (totals D).1).1).1).1=materialize D count from value]
    rfl

def reduceWithMeasuredReplica {m : ℕ} (D : Input m) : (Input.Result m × ℕ) × ℕ :=
  reduceUsing MeasuredCostReplica.build D

theorem reduceWithMeasuredReplica_charge {m B : ℕ} (D : Input m) (vertices : m ≤ B)
    (clones : replicaCount (reduce D).1 ≤ B) :
    ∃ fee ≤ MeasuredCostReplica.budget B, reduceWithMeasuredReplica D=(reduce D,fee) :=
  reduceUsing_charge MeasuredCostReplica.build (fun input counts => MeasuredCostReplica.build_value input counts)
    D clones (fun counts fit => MeasuredCostReplica.build_paid D counts vertices fit)

end DirectedFlowCutGap.MeasuredVertexReplicaReduction
