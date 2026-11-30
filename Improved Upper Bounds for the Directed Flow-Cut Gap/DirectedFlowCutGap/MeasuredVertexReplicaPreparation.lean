import DirectedFlowCutGap.BinaryPortPreparation
import DirectedFlowCutGap.MeasuredVertexReplicaReduction

/-! The closed-port preparation and positive-objective cost replica share a
measured execution, with the earlier reduction and accounting fields retained. -/
namespace DirectedFlowCutGap.MeasuredVertexReplicaPreparation

open EncodedUnitCostReplication
open EncodedUnitCostPreparation (Reduction build build_size_le build_clone_count empty_objective_zero)
open BinaryPortPreparation (buildWithMeasuredSurvivors buildWithClosedLayout buildClosed
  prepareAndReduceMeasuredSurvivors)
open BinaryVertexReductionArithmetic (reduce reduce_value)
open MeasuredVertexReplicaReduction (replicaCount reduceWithMeasuredReplica reduceWithMeasuredReplica_charge)

private theorem build_replicaCount {n : ℕ} (D : Input n) :
    replicaCount (reduce (build D).data).1 ≤ 4*n^2 := by
  rw [reduce_value]
  by_cases zero : (build D).data.totals.objective.num=0
  · rw [Input.reduce_zero _ zero]
    exact Nat.zero_le _
  · have positive : 0<n := by
      by_contra! cap
      have empty : n=0 := Nat.eq_zero_of_le_zero cap
      subst n
      exact zero (empty_objective_zero D)
    rw [Input.reduce_positive _ zero]
    exact build_clone_count D positive zero

def prepare {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ :=
  let ready := buildWithMeasuredSurvivors D
  let expansion := reduceWithMeasuredReplica ready.1.1.data
  ((⟨ready.1.1,expansion.1.1⟩,ready.1.2+expansion.1.2+4),ready.2+expansion.2)

def budget {R : Type*} [Semiring R] (n : R) : R := MeasuredCostReplica.budget (3*n+4*n^2)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n,
      prepare D=((prepareAndReduceMeasuredSurvivors D).1,(prepareAndReduceMeasuredSurvivors D).2+fee) := by
  let ready := buildWithMeasuredSurvivors D
  obtain ⟨survivorFee,_,survivorEq⟩ := BinaryPortPreparation.buildWithMeasuredSurvivors_charge D
  obtain ⟨layoutFee,_,layoutEq⟩ := BinaryPortPreparation.buildWithClosedLayout_refines D
  have aligned : ready.1.1={build D with work := (buildClosed D).1.work} := by
    change (buildWithMeasuredSurvivors D).1.1=_
    rw [survivorEq,layoutEq]
    exact (BinaryPortPreparation.buildClosed_refines D).1.trans
      (congrArg (fun P => {P with work := (buildClosed D).1.work}) (BinaryPortPreparation.build_value D))
  have vertices : ready.1.1.size ≤ 3*n := by
    rw [aligned]
    exact build_size_le D
  have clones : replicaCount (reduce ready.1.1.data).1 ≤ 4*n^2 := by
    rw [aligned]
    exact build_replicaCount D
  obtain ⟨fee,bounded,joined⟩ := reduceWithMeasuredReplica_charge ready.1.1.data
    (vertices.trans (Nat.le_add_right _ _)) (clones.trans (Nat.le_add_left _ _))
  refine ⟨fee,bounded,?_⟩
  unfold prepare
  dsimp only
  rw [joined]
  rfl

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m := by
  apply MeasuredCostReplica.budget_mono
  gcongr

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,MeasuredCostReplica.budget_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat]

end DirectedFlowCutGap.MeasuredVertexReplicaPreparation
