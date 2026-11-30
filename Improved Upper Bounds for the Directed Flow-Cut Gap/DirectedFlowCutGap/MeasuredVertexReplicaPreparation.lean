import DirectedFlowCutGap.BinaryPortPreparation
import DirectedFlowCutGap.MeasuredVertexReplicaReduction

/-! The closed-port preparation and positive-objective cost replica share a
measured execution, with the earlier reduction and accounting fields retained. -/
namespace DirectedFlowCutGap.MeasuredVertexReplicaPreparation

open EncodedUnitCostReplication
open EncodedUnitCostPreparation (Reduction build build_size_le build_clone_count empty_objective_zero)
open BinaryPortPreparation (MeasuredBuilder buildWithMeasuredSurvivors buildWithClosedLayout buildClosed
  prepareAndReduceClosedLayout prepareAndReduceMeasuredSurvivors)
open BinaryVertexReductionArithmetic (reduce reduce_value)
open MeasuredVertexReplicaReduction (replicaCount ReplicaBuilder reduceUsing reduceUsing_charge)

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

def prepareWithBuilders (buildPorts : MeasuredBuilder) (buildReplica : ReplicaBuilder)
    {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ :=
  let ready := buildPorts D
  let expansion := reduceUsing buildReplica ready.1.1.data
  ((⟨ready.1.1,expansion.1.1⟩,ready.1.2+expansion.1.2+4),ready.2+expansion.2)

def dimension {R : Type*} [Semiring R] (n : R) : R := 3*n+4*n^2

private theorem replica_charge (buildReplica : ReplicaBuilder) (sound : ReplicaBuilder.Sound buildReplica)
    {n bound : ℕ} (D : Input n)
    (buildPaid : ∀ {m : ℕ} (P : Input m) (counts : Vector ℕ m), m ≤ dimension n →
      (cloneList counts).length ≤ dimension n → (buildReplica P counts).2 ≤ bound) :
    let P := (buildWithClosedLayout D).1.data
    ∃ fee ≤ bound, reduceUsing buildReplica P=(reduce P,fee) := by
  let ready := buildWithClosedLayout D
  obtain ⟨layoutFee,_,layoutEq⟩ := BinaryPortPreparation.buildWithClosedLayout_refines D
  have aligned : ready.1={build D with work := (buildClosed D).1.work} := by
    change (buildWithClosedLayout D).1=_
    rw [layoutEq]
    exact (BinaryPortPreparation.buildClosed_refines D).1.trans
      (congrArg (fun P => {P with work := (buildClosed D).1.work}) (BinaryPortPreparation.build_value D))
  have vertices : ready.1.size ≤ 3*n := by
    rw [aligned]
    exact build_size_le D
  have clones : replicaCount (reduce ready.1.data).1 ≤ 4*n^2 := by
    rw [aligned]
    exact build_replicaCount D
  have size : ready.1.size ≤ dimension n := vertices.trans (Nat.le_add_right _ _)
  have count : replicaCount (reduce ready.1.data).1 ≤ dimension n := clones.trans (Nat.le_add_left _ _)
  exact reduceUsing_charge buildReplica sound ready.1.data count
    (fun counts fit => buildPaid ready.1.data counts size fit)

theorem prepareWithBuilders_charge (buildPorts : MeasuredBuilder)
    (buildReplica : ReplicaBuilder) (sound : ReplicaBuilder.Sound buildReplica)
    {n portBound replicaBound : ℕ} (D : Input n)
    (portPaid : ∃ fee ≤ portBound, buildPorts D=(buildWithClosedLayout D,fee))
    (replicaPaid : ∀ {m : ℕ} (P : Input m) (counts : Vector ℕ m), m ≤ dimension n →
      (cloneList counts).length ≤ dimension n → (buildReplica P counts).2 ≤ replicaBound) :
    ∃ fee ≤ portBound+replicaBound,
      prepareWithBuilders buildPorts buildReplica D=(prepareAndReduceClosedLayout D,fee) := by
  obtain ⟨ports,portsPaid,portsEq⟩ := portPaid
  obtain ⟨copies,copiesPaid,copiesEq⟩ := replica_charge buildReplica sound D replicaPaid
  refine ⟨ports+copies,Nat.add_le_add portsPaid copiesPaid,?_⟩
  unfold prepareWithBuilders
  dsimp only
  rw [portsEq,copiesEq]
  rfl

theorem prepareWithBuilders_work (buildPorts : MeasuredBuilder)
    (buildReplica : ReplicaBuilder) (sound : ReplicaBuilder.Sound buildReplica)
    {n portBound replicaBound closureCap : ℕ} (D : Input n)
    (portPaid :
      let prior := buildWithClosedLayout D
      let work := (buildPorts D).1.1.work
      ∃ fee ≤ portBound, buildPorts D=(({prior.1 with work := work},prior.2),fee) ∧
        work ≤ prior.1.work+closureCap)
    (replicaPaid : ∀ {m : ℕ} (P : Input m) (counts : Vector ℕ m), m ≤ dimension n →
      (cloneList counts).length ≤ dimension n → (buildReplica P counts).2 ≤ replicaBound) :
    let prior := prepareAndReduceClosedLayout D
    ∃ work fee, prepareWithBuilders buildPorts buildReplica D=((prior.1.withPreparationWork work,prior.2),fee) ∧
      work ≤ prior.1.prepared.work+closureCap ∧ fee ≤ portBound+replicaBound := by
  obtain ⟨ports,portsPaid,portsEq,closurePaid⟩ := portPaid
  obtain ⟨copies,copiesPaid,copiesEq⟩ := replica_charge buildReplica sound D replicaPaid
  refine ⟨(buildPorts D).1.1.work,ports+copies,?_,closurePaid,Nat.add_le_add portsPaid copiesPaid⟩
  let work := (buildPorts D).1.1.work
  have same : buildPorts D=(( {(buildWithClosedLayout D).1 with work := work},(buildWithClosedLayout D).2),ports) := portsEq
  change prepareWithBuilders buildPorts buildReplica D=
    (((prepareAndReduceClosedLayout D).1.withPreparationWork work,(prepareAndReduceClosedLayout D).2),ports+copies)
  unfold prepareWithBuilders
  dsimp only
  rw [same,copiesEq]
  rfl

theorem prepareWithBuilders_accounting (buildPorts : MeasuredBuilder)
    (buildReplica : ReplicaBuilder) (sound : ReplicaBuilder.Sound buildReplica)
    {n portBound replicaBound closureCap layoutCap : ℕ} (D : Input n)
    (portPaid :
      let prior := buildWithClosedLayout D
      let next := buildPorts D
      ∃ fee ≤ portBound, next=(({prior.1 with work := next.1.1.work},next.1.2),fee) ∧
        next.1.1.work ≤ prior.1.work+closureCap ∧ next.1.2 ≤ prior.2+layoutCap)
    (replicaPaid : ∀ {m : ℕ} (P : Input m) (counts : Vector ℕ m), m ≤ dimension n →
      (cloneList counts).length ≤ dimension n → (buildReplica P counts).2 ≤ replicaBound) :
    let prior := prepareAndReduceClosedLayout D
    ∃ work arithmetic fee, prepareWithBuilders buildPorts buildReplica D=((prior.1.withPreparationWork work,arithmetic),fee) ∧
      work ≤ prior.1.prepared.work+closureCap ∧ arithmetic ≤ prior.2+layoutCap ∧ fee ≤ portBound+replicaBound := by
  obtain ⟨ports,portsPaid,portsEq,closurePaid,layoutPaid⟩ := portPaid
  obtain ⟨copies,copiesPaid,copiesEq⟩ := replica_charge buildReplica sound D replicaPaid
  let work := (buildPorts D).1.1.work
  let portFee := (buildPorts D).1.2
  let replicaFee := (reduce (buildWithClosedLayout D).1.data).2
  have same : buildPorts D=(( {(buildWithClosedLayout D).1 with work := work},portFee),ports) := portsEq
  refine ⟨work,portFee+replicaFee+4,ports+copies,?_,closurePaid,?_,Nat.add_le_add portsPaid copiesPaid⟩
  · unfold prepareWithBuilders
    dsimp only
    rw [same,copiesEq]
    rfl
  · change portFee+replicaFee+4 ≤ (buildWithClosedLayout D).2+replicaFee+4+layoutCap
    change portFee ≤ (buildWithClosedLayout D).2+layoutCap at layoutPaid
    omega

def prepareUsing (buildReplica : ReplicaBuilder) {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ :=
  prepareWithBuilders buildWithMeasuredSurvivors buildReplica D

theorem prepareUsing_charge (buildReplica : ReplicaBuilder) (sound : ReplicaBuilder.Sound buildReplica)
    {n bound : ℕ} (D : Input n)
    (buildPaid : ∀ {m : ℕ} (P : Input m) (counts : Vector ℕ m), m ≤ dimension n →
      (cloneList counts).length ≤ dimension n → (buildReplica P counts).2 ≤ bound) :
    ∃ fee ≤ bound,
      prepareUsing buildReplica D=((prepareAndReduceMeasuredSurvivors D).1,(prepareAndReduceMeasuredSurvivors D).2+fee) := by
  obtain ⟨ports,_,portsEq⟩ := BinaryPortPreparation.buildWithMeasuredSurvivors_charge D
  obtain ⟨copies,copiesPaid,copiesEq⟩ := replica_charge buildReplica sound D buildPaid
  refine ⟨copies,copiesPaid,?_⟩
  unfold prepareUsing prepareWithBuilders prepareAndReduceMeasuredSurvivors
  dsimp only
  rw [portsEq,copiesEq]
  rfl

def prepare {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ := prepareUsing MeasuredCostReplica.build D

def budget {R : Type*} [Semiring R] (n : R) : R := MeasuredCostReplica.budget (dimension n)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n,
      prepare D=((prepareAndReduceMeasuredSurvivors D).1,(prepareAndReduceMeasuredSurvivors D).2+fee) :=
  prepareUsing_charge MeasuredCostReplica.build (fun input counts => MeasuredCostReplica.build_value input counts) D
    (fun input counts vertices copies => MeasuredCostReplica.build_paid input counts vertices copies)

theorem dimension_mono {n m : ℕ} (size : n ≤ m) : dimension n ≤ dimension m := by
  unfold dimension
  gcongr

theorem dimension_eval (n : Polynomial ℕ) (x : ℕ) : (dimension n).eval x=dimension (n.eval x) := by
  simp [dimension]

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m :=
  MeasuredCostReplica.budget_mono (dimension_mono size)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,MeasuredCostReplica.budget_eval,dimension_eval]

end DirectedFlowCutGap.MeasuredVertexReplicaPreparation
