import DirectedFlowCutGap.ClosedPortInputLayout
import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.BinaryUniformArithmetic
import DirectedFlowCutGap.MeasuredSurvivorPreparation

/-! Binary low-mask and retained core-weight operations for the weighted
vertex preparation, followed by the measured binary replication arithmetic. -/

namespace DirectedFlowCutGap.BinaryPortPreparation

open RawNonnegativeRational EncodedUnitCostReplication EncodedPortPreparation
open EncodedUnitCostPreparation
open BinaryVertexReductionArithmetic (batch batch_value batch_paid)
open VertexReductionWidths (InputFits)

private def dataWith {n : ℕ} (D : Input n) (low : Vector Bool n) : EncodedShortcutReachability.Input (3*n) :=
  { adjacency := Vector.ofFn (fun i => Vector.ofFn (fun j => portAdj D (decodePort i) (decodePort j)))
    removed := Vector.ofFn fun i => match decodePort i with
      | .inl v => low[v.val]
      | .inr _ => false }

private def weightWith {n : ℕ} (weights : Vector Code n) : Port n → Code
  | .inl v => weights[v.val]
  | .inr _ => Code.zero

private def doubled (q : Code) : Code × ℕ :=
  let mul := BinaryRawRational.mul (Code.ofNat 2) q
  let clip := BinaryUniformArithmetic.clip mul.1
  (clip.1,mul.2+clip.2+4)

private def prepareInputs {n : ℕ} (D : Input n) : (Vector Bool n × Vector Code n) × ℕ :=
  let threshold := BinaryRawRational.div Code.one (Code.ofNat (2*n))
  let low := batch (fun i => BinaryRawRational.le D.weights[i.val] threshold.1)
  let weights := batch (fun i => doubled D.weights[i.val])
  ((low.1,weights.1),threshold.2+low.2+weights.2+8)

private def buildUsingLayout {n : ℕ}
    (layout : Input n → Vector Bool n → EncodedShortcutReachability.Input (3*n) × ℕ)
    (matrix : EncodedShortcutReachability.Input (3*n) → EncodedShortcutReachability.Input.Matrix (3*n))
    (D : Input n) : (Prepared n × ℕ) × ℕ :=
  let ready := prepareInputs D
  let port := layout D ready.1.1
  ((buildFromMatrix D port.1 (weightWith ready.1.2) (matrix port.1),ready.2),port.2)

private def buildUsing {n : ℕ}
    (matrix : EncodedShortcutReachability.Input (3*n) → EncodedShortcutReachability.Input.Matrix (3*n))
    (D : Input n) : Prepared n × ℕ :=
  (buildUsingLayout (fun input low => (dataWith input low,0)) matrix D).1

def build {n : ℕ} (D : Input n) : Prepared n × ℕ :=
  buildUsing EncodedShortcutReachability.Input.materialize D

abbrev ShortcutClosure := ∀ {m : ℕ}, EncodedShortcutReachability.Input m → RetainedGridState.PairFlags m × ℕ

private def closureMatrix (close : ShortcutClosure) {m : ℕ} (P : EncodedShortcutReachability.Input m) :
    EncodedShortcutReachability.Input.Matrix m :=
  let checked := close P
  ⟨checked.1,checked.2⟩

private def closedMatrix {m : ℕ} (P : EncodedShortcutReachability.Input m) : EncodedShortcutReachability.Input.Matrix m :=
  closureMatrix ClosedShortcutMatrix.run P

def buildClosed {n : ℕ} (D : Input n) : Prepared n × ℕ :=
  buildUsing closedMatrix D

private theorem assembleClosed_paid {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weight : Port n → Code) :
    (buildFromMatrix D P weight (closedMatrix P)).work ≤
      (buildWith D P weight).work+ClosedShortcutMatrix.budget (3*n) := by
  calc
    _ ≤ (buildFromMatrix D P weight (closedMatrix P)).work+P.materialize.work := Nat.le_add_right _ _
    _ = (buildWith D P weight).work+(closedMatrix P).work := buildFromMatrix_work D P weight (closedMatrix P)
    _ ≤ _ := Nat.add_le_add_left (ClosedShortcutMatrix.run_paid P) _

theorem buildClosed_refines {n : ℕ} (D : Input n) :
    (buildClosed D).1={ (build D).1 with work := (buildClosed D).1.work } ∧
    (buildClosed D).2=(build D).2 ∧
    (buildClosed D).1.work ≤ (build D).1.work+ClosedShortcutMatrix.budget (3*n) := by
  unfold buildClosed build buildUsing buildUsingLayout
  dsimp only [prepareInputs]
  exact ⟨buildFromMatrix_replace _ _ _ _ (ClosedShortcutMatrix.run_value _),rfl,assembleClosed_paid _ _ _⟩

def buildWithClosedLayout {n : ℕ} (D : Input n) : Prepared n × ℕ :=
  let result := buildUsingLayout ClosedPortInputLayout.run closedMatrix D
  (result.1.1,result.1.2+result.2)

theorem buildWithClosedLayout_refines {n : ℕ} (D : Input n) :
    ∃ fee ≤ ClosedPortInputLayout.budget n,
      buildWithClosedLayout D=((buildClosed D).1,(buildClosed D).2+fee) := by
  let threshold := BinaryRawRational.div Code.one (Code.ofNat (2*n))
  let low := (batch (fun i : Fin n => BinaryRawRational.le D.weights[i.val] threshold.1)).1
  let layout := ClosedPortInputLayout.run D low
  have fields : layout.1=dataWith D low := ClosedPortInputLayout.run_value D low
  refine ⟨layout.2,ClosedPortInputLayout.run_paid D low,?_⟩
  unfold buildWithClosedLayout buildClosed buildUsing buildUsingLayout
  dsimp only [prepareInputs]
  change (buildFromMatrix D layout.1 _ (closedMatrix layout.1),_) =
    (buildFromMatrix D (dataWith D low) _ (closedMatrix (dataWith D low)),_)
  rw [fields]

abbrev MeasuredBuilder := ∀ {n : ℕ}, Input n → (Prepared n × ℕ) × ℕ

abbrev Layout := ∀ {n : ℕ}, Input n → Vector Bool n → EncodedShortcutReachability.Input (3*n) × ℕ

def buildWithLayoutAndClosure (layout : Layout) (close : ShortcutClosure)
    (buildMatrix : MeasuredSurvivorMatrix.Builder) : MeasuredBuilder := fun D =>
  let ready := prepareInputs D
  let port := layout D ready.1.1
  let retained := MeasuredSurvivorPreparation.buildUsing buildMatrix D port.1 ready.1.2 (closureMatrix close port.1)
  ((retained.1,ready.2+port.2),retained.2)

def buildWithClosure (close : ShortcutClosure) (buildMatrix : MeasuredSurvivorMatrix.Builder) : MeasuredBuilder :=
  buildWithLayoutAndClosure ClosedPortInputLayout.run close buildMatrix

def buildWithSurvivorMatrix (buildMatrix : MeasuredSurvivorMatrix.Builder) : MeasuredBuilder :=
  buildWithClosure ClosedShortcutMatrix.run buildMatrix

theorem buildWithClosure_charge (close : ShortcutClosure) (buildMatrix : MeasuredSurvivorMatrix.Builder)
    (sound : MeasuredSurvivorMatrix.Builder.Sound buildMatrix) {n bound closureCap : ℕ} (D : Input n)
    (closeValue : ∀ P : EncodedShortcutReachability.Input (3*n), (close P).1=(ClosedShortcutMatrix.run P).1)
    (closePaid : ∀ P : EncodedShortcutReachability.Input (3*n), (close P).2 ≤ closureCap)
    (matrixPaid : ∀ {k : ℕ} (matrix : RetainedGridState.PairFlags (3*n)) (ports : Vector (Fin (3*n)) k),
      k ≤ 3*n → (buildMatrix matrix ports).2 ≤ bound) :
    let next := buildWithClosure close buildMatrix D
    let prior := buildWithClosedLayout D
    ∃ fee ≤ MeasuredSurvivorPreparation.budgetWithMatrix n bound,
      next=(({prior.1 with work := next.1.1.work},prior.2),fee) ∧ next.1.1.work ≤ prior.1.work+closureCap := by
  let ready := prepareInputs D
  let port := ClosedPortInputLayout.run D ready.1.1
  let matrix := closureMatrix close port.1
  let retained := MeasuredSurvivorPreparation.buildUsing buildMatrix D port.1 ready.1.2 matrix
  let weight := MeasuredSurvivorPreparation.portWeight ready.1.2
  have paid := MeasuredSurvivorPreparation.buildUsing_paid buildMatrix D port.1 ready.1.2 matrix
    (matrixPaid matrix.adjacency)
  have value : retained.1=buildFromMatrix D port.1 weight matrix :=
    MeasuredSurvivorPreparation.buildUsing_value buildMatrix sound D port.1 ready.1.2 matrix
  have same : matrix.adjacency=(closedMatrix port.1).adjacency := closeValue port.1
  have fees : matrix.work ≤ closureCap := closePaid port.1
  refine ⟨retained.2,paid,?_⟩
  change ((retained.1,ready.2+port.2),retained.2)=
    (({buildFromMatrix D port.1 weight (closedMatrix port.1) with work := retained.1.work},ready.2+port.2),retained.2) ∧
    retained.1.work ≤ (buildFromMatrix D port.1 weight (closedMatrix port.1)).work+closureCap
  rw [value]
  refine ⟨?_,?_⟩
  · simp only [buildFromMatrix,same]
  · have left := buildFromMatrix_work D port.1 weight matrix
    have right := buildFromMatrix_work D port.1 weight (closedMatrix port.1)
    omega

theorem buildWithLayoutAndClosure_charge (layout : Layout) (close : ShortcutClosure)
    (buildMatrix : MeasuredSurvivorMatrix.Builder) (sound : MeasuredSurvivorMatrix.Builder.Sound buildMatrix)
    {n bound closureCap layoutCap : ℕ} (D : Input n)
    (layoutValue : ∀ low : Vector Bool n, (layout D low).1=(ClosedPortInputLayout.run D low).1)
    (layoutPaid : ∀ low : Vector Bool n, (layout D low).2 ≤ layoutCap)
    (closeValue : ∀ P : EncodedShortcutReachability.Input (3*n), (close P).1=(ClosedShortcutMatrix.run P).1)
    (closePaid : ∀ P : EncodedShortcutReachability.Input (3*n), (close P).2 ≤ closureCap)
    (matrixPaid : ∀ {k : ℕ} (matrix : RetainedGridState.PairFlags (3*n)) (ports : Vector (Fin (3*n)) k),
      k ≤ 3*n → (buildMatrix matrix ports).2 ≤ bound) :
    let next := buildWithLayoutAndClosure layout close buildMatrix D
    let prior := buildWithClosedLayout D
    ∃ fee ≤ MeasuredSurvivorPreparation.budgetWithMatrix n bound,
      next=(({prior.1 with work := next.1.1.work},next.1.2),fee) ∧
      next.1.1.work ≤ prior.1.work+closureCap ∧ next.1.2 ≤ prior.2+layoutCap := by
  let ready := prepareInputs D
  let port := layout D ready.1.1
  let original := ClosedPortInputLayout.run D ready.1.1
  let matrix := closureMatrix close port.1
  let retained := MeasuredSurvivorPreparation.buildUsing buildMatrix D port.1 ready.1.2 matrix
  let weight := MeasuredSurvivorPreparation.portWeight ready.1.2
  have portEq : port.1=original.1 := layoutValue ready.1.1
  have paid := MeasuredSurvivorPreparation.buildUsing_paid buildMatrix D port.1 ready.1.2 matrix
    (matrixPaid matrix.adjacency)
  have value : retained.1=buildFromMatrix D port.1 weight matrix :=
    MeasuredSurvivorPreparation.buildUsing_value buildMatrix sound D port.1 ready.1.2 matrix
  have same : matrix.adjacency=(closedMatrix original.1).adjacency := by
    change (close port.1).1=(ClosedShortcutMatrix.run original.1).1
    rw [portEq]
    exact closeValue original.1
  have fees : matrix.work ≤ closureCap := closePaid port.1
  have setup : port.2 ≤ layoutCap := layoutPaid ready.1.1
  refine ⟨retained.2,paid,?_⟩
  change ((retained.1,ready.2+port.2),retained.2)=
    (({buildFromMatrix D original.1 weight (closedMatrix original.1) with work := retained.1.work},
      ready.2+port.2),retained.2) ∧
    retained.1.work ≤ (buildFromMatrix D original.1 weight (closedMatrix original.1)).work+closureCap ∧
    ready.2+port.2 ≤ ready.2+original.2+layoutCap
  rw [value,portEq]
  refine ⟨?_,?_,by omega⟩
  · simp only [buildFromMatrix,same]
  · have left := buildFromMatrix_work D original.1 weight matrix
    have right := buildFromMatrix_work D original.1 weight (closedMatrix original.1)
    omega

theorem buildWithSurvivorMatrix_charge (buildMatrix : MeasuredSurvivorMatrix.Builder)
    (sound : MeasuredSurvivorMatrix.Builder.Sound buildMatrix) {n bound : ℕ} (D : Input n)
    (matrixPaid : ∀ {k : ℕ} (matrix : RetainedGridState.PairFlags (3*n)) (ports : Vector (Fin (3*n)) k),
      k ≤ 3*n → (buildMatrix matrix ports).2 ≤ bound) :
    ∃ fee ≤ MeasuredSurvivorPreparation.budgetWithMatrix n bound,
      buildWithSurvivorMatrix buildMatrix D=(buildWithClosedLayout D,fee) := by
  let ready := prepareInputs D
  let port := ClosedPortInputLayout.run D ready.1.1
  let retained := MeasuredSurvivorPreparation.buildUsing buildMatrix D port.1 ready.1.2 (closedMatrix port.1)
  have paid := MeasuredSurvivorPreparation.buildUsing_paid buildMatrix D port.1 ready.1.2 (closedMatrix port.1)
    (matrixPaid (closedMatrix port.1).adjacency)
  refine ⟨retained.2,paid,?_⟩
  change ((retained.1,ready.2+port.2),retained.2)=(buildWithClosedLayout D,retained.2)
  have same := MeasuredSurvivorPreparation.buildUsing_value buildMatrix sound D port.1 ready.1.2 (closedMatrix port.1)
  change retained.1=_ at same
  rw [same]
  rfl

def buildWithMeasuredSurvivors {n : ℕ} (D : Input n) : (Prepared n × ℕ) × ℕ :=
  buildWithSurvivorMatrix MeasuredSurvivorMatrix.run D

theorem buildWithMeasuredSurvivors_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ MeasuredSurvivorPreparation.budget n,
      buildWithMeasuredSurvivors D=(buildWithClosedLayout D,fee) :=
  buildWithSurvivorMatrix_charge MeasuredSurvivorMatrix.run MeasuredSurvivorMatrix.run_sound D
    (fun matrix ports fit => MeasuredSurvivorMatrix.run_paid matrix ports fit)

@[simp] theorem build_value {n : ℕ} (D : Input n) : (build D).1=EncodedUnitCostPreparation.build D := by
  let low := batch (fun i : Fin n => BinaryRawRational.le D.weights[i.val]
    (BinaryRawRational.div Code.one (Code.ofNat (2*n))).1)
  let weights := batch (fun i : Fin n => doubled D.weights[i.val])
  have eq : low.1=lowMask D := by simp only [low,batch_value,BinaryRawRational.div_value,BinaryRawRational.le_value,lowMask]
  have data : dataWith D low.1=portData D := by rw [eq]; rfl
  have w : weightWith weights.1=preparedWeightCode D := by
    funext x
    cases x with
    | inl v => simp only [weights,batch_value,weightWith,Vector.getElem_ofFn,doubled,BinaryRawRational.mul_value,
        BinaryUniformArithmetic.clip_value,preparedWeightCode]
    | inr p => rfl
  change buildWith D (dataWith D low.1) (weightWith weights.1)=_
  rw [data,w]
  rfl

def portBudget {R : Type*} [Semiring R] (n b : R) : R :=
  let W := b+2*n+1
  BinaryRawRational.budget W+(n*BinaryRawRational.budget W+8*n+4)+
    (n*(2*BinaryRawRational.budget W+8)+8*n+4)+8

set_option maxHeartbeats 650000 in
private theorem build_paid {n b : ℕ} (D : Input n) (fits : InputFits D b) : (build D).2 ≤ portBudget n b := by
  let W := b+2*n+1
  let q := BinaryRawRational.div Code.one (Code.ofNat (2*n))
  have base : (Code.ofNat (2*n)).Bounded (2*n) := ⟨(2*n).lt_two_pow_self.le,Nat.one_le_two_pow⟩
  have hn : (Code.ofNat (2*n)).Bounded W :=
    Code.bounded_mono base (by unfold W; omega)
  have h := BinaryRawRational.div_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) hn
  have fit : q.1.Bounded W := by
    change (BinaryRawRational.div Code.one _).1.Bounded _
    rw [BinaryRawRational.div_value]
    simpa only [Nat.zero_add] using Code.bounded_div Code.bounded_one hn
  have low := batch_paid (fun i : Fin n => BinaryRawRational.le D.weights[i.val] q.1)
    (fun i => BinaryRawRational.le_paid (Code.bounded_mono (fits.weights i) (by unfold W; omega)) fit)
  have weights := batch_paid (fun i : Fin n => doubled D.weights[i.val]) (cap:=2*BinaryRawRational.budget W+8) (fun i => by
    have two : (Code.ofNat 2).Bounded 1 := ⟨by decide,by decide⟩
    have twoW : (Code.ofNat 2).Bounded W := Code.bounded_mono two (by unfold W; omega)
    have weightW := Code.bounded_mono (fits.weights i) (show b ≤ W by unfold W; omega)
    have mul := BinaryRawRational.mul_paid twoW weightW
    have bounded : (BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]).1.Bounded W := by
      rw [BinaryRawRational.mul_value]
      exact Code.bounded_mono (Code.bounded_mul two (fits.weights i)) (by unfold W; omega)
    have clip := BinaryUniformArithmetic.clip_paid bounded
    unfold doubled
    dsimp only
    change (BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]).2 ≤ BinaryRawRational.budget W at mul
    omega)
  change q.2+(batch (fun i : Fin n => BinaryRawRational.le D.weights[i.val] q.1)).2+
    (batch (fun i : Fin n => doubled D.weights[i.val])).2+8 ≤ _
  unfold portBudget
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h low) weights) _

private def reduceBuilt {n : ℕ} (p : Prepared n × ℕ) : EncodedUnitCostPreparation.Reduction n × ℕ :=
  let r := BinaryVertexReductionArithmetic.reduce p.1.data
  (⟨p.1,r.1⟩,p.2+r.2+4)

def prepareAndReduce {n : ℕ} (D : Input n) : EncodedUnitCostPreparation.Reduction n × ℕ :=
  reduceBuilt (build D)

def prepareAndReduceClosed {n : ℕ} (D : Input n) : EncodedUnitCostPreparation.Reduction n × ℕ :=
  reduceBuilt (buildClosed D)

theorem prepareAndReduceClosed_refines {n : ℕ} (D : Input n) :
    (prepareAndReduceClosed D).1=(prepareAndReduce D).1.withPreparationWork (buildClosed D).1.work ∧
    (prepareAndReduceClosed D).2=(prepareAndReduce D).2 ∧
    (prepareAndReduceClosed D).1.work ≤ (prepareAndReduce D).1.work+ClosedShortcutMatrix.budget (3*n) := by
  obtain ⟨prepared,binary,paid⟩ := buildClosed_refines D
  unfold prepareAndReduceClosed prepareAndReduce reduceBuilt Reduction.withPreparationWork Reduction.work
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [prepared]
  · rw [prepared,binary]
  · rw [prepared]
    dsimp only
    omega

def prepareAndReduceClosedLayout {n : ℕ} (D : Input n) : EncodedUnitCostPreparation.Reduction n × ℕ :=
  reduceBuilt (buildWithClosedLayout D)

theorem prepareAndReduceClosedLayout_refines {n : ℕ} (D : Input n) :
    ∃ fee ≤ ClosedPortInputLayout.budget n,
      prepareAndReduceClosedLayout D=((prepareAndReduceClosed D).1,(prepareAndReduceClosed D).2+fee) := by
  obtain ⟨fee,bounded,same⟩ := buildWithClosedLayout_refines D
  refine ⟨fee,bounded,?_⟩
  unfold prepareAndReduceClosedLayout prepareAndReduceClosed
  rw [same]
  simp only [reduceBuilt]
  apply Prod.ext
  · rfl
  · ac_rfl

def prepareAndReduceMeasuredSurvivors {n : ℕ} (D : Input n) :
    (EncodedUnitCostPreparation.Reduction n × ℕ) × ℕ :=
  let ready := buildWithMeasuredSurvivors D
  (reduceBuilt ready.1,ready.2)

theorem prepareAndReduceMeasuredSurvivors_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ MeasuredSurvivorPreparation.budget n,
      prepareAndReduceMeasuredSurvivors D=(prepareAndReduceClosedLayout D,fee) := by
  obtain ⟨fee,paid,same⟩ := buildWithMeasuredSurvivors_charge D
  refine ⟨fee,paid,?_⟩
  simp only [prepareAndReduceMeasuredSurvivors,prepareAndReduceClosedLayout,same]

@[simp] theorem prepareAndReduce_value {n : ℕ} (D : Input n) :
    (prepareAndReduce D).1=EncodedUnitCostPreparation.prepareAndReduce D := by
  simp only [prepareAndReduce,reduceBuilt,BinaryVertexReductionArithmetic.reduce_value]
  exact congrArg (fun p : Prepared n => (⟨p,p.data.reduce⟩ : Reduction n)) (build_value D)

theorem prepareAndReduce_paid {n b : ℕ} (D : Input n) (fits : InputFits D b) :
    (prepareAndReduce D).2 ≤ portBudget n b+BinaryVertexReductionArithmetic.reductionBudget (3*n) (b+1)+4 := by
  have w : InputFits (build D).1.data (b+1) := (build_value D).symm ▸ VertexReductionWidths.prepared_fields D fits
  have h := BinaryVertexReductionArithmetic.reduce_paid (build D).1.data w
  have size : (build D).1.size ≤ 3*n := (build_value D).symm ▸ build_size_le D
  have larger : BinaryVertexReductionArithmetic.reductionBudget (build D).1.size (b+1) ≤
      BinaryVertexReductionArithmetic.reductionBudget (3*n) (b+1) := by
    unfold BinaryVertexReductionArithmetic.reductionBudget BinaryVertexReductionArithmetic.aggregateWidth
      BinaryVertexReductionArithmetic.normalizedWidth BinaryRawRational.budget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (build_paid D fits) (h.trans larger)) _

end DirectedFlowCutGap.BinaryPortPreparation
