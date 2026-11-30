import DirectedFlowCutGap.GuardedCutoffWork
import DirectedFlowCutGap.PhysicalAmplifiedBinaryVertex
import DirectedFlowCutGap.BinaryUniformChainControl

/-! Preserve incurred work through the existing binary preprocessing and mask
pullbacks, including the case where packed rounding exhausts its tape. -/
namespace DirectedFlowCutGap.PaidVertexRounding

open BinaryArithmetic RetainedGridState RawNonnegativeRational
open EncodedUnitCostReplication
open PhysicalBinaryVertexRounding (Result)
open PhysicalCoverAccess (Read)
open VertexReductionWidths (InputFits)

private def project {n m : ℕ} (decode : Flags m → Flags n × ℕ) (work arithmeticBase arithmeticEnd : ℕ)
    (r : Read (Result m)) : Read (Result n) :=
  let base := work+arithmeticBase+arithmeticEnd+r.2
  match r.1 with
  | none => (none,base)
  | some result =>
      let pulled := decode result.cut.mask
      (some ⟨⟨pulled.1,result.cut.suffix,work+result.cut.paid+pulled.2⟩,
        arithmeticBase+result.arithmetic+arithmeticEnd⟩,base+pulled.2)

private theorem project_value {n m : ℕ} (decode : Flags m → Flags n × ℕ) (work arithmeticBase arithmeticEnd : ℕ)
    (r : Read (Result m)) : (project decode work arithmeticBase arithmeticEnd r).1=r.1.map (fun result =>
      ⟨PhysicalVertexRounding.project decode work result.cut,arithmeticBase+result.arithmetic+arithmeticEnd⟩) := by
  unfold project
  cases r.1 <;> rfl

private theorem project_add_cost {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (work first last : ℕ) (r : Read (Result m)) (fee : ℕ) :
    project decode work first last (r.1,r.2+fee) =
      ((project decode work first last r).1,(project decode work first last r).2+fee) := by
  unfold project
  cases r.1 <;> simp only [Nat.add_left_comm,Nat.add_comm]

private theorem project_paid {n m : ℕ} (decode : Flags m → Flags n × ℕ) (work arithmeticBase arithmeticEnd : ℕ)
    (r : Read (Result m)) {prepare core finish : ℕ} (first : work+arithmeticBase+arithmeticEnd ≤ prepare)
    (round : r.2 ≤ core) (each : ∀ mask, (decode mask).2 ≤ finish) :
    (project decode work arithmeticBase arithmeticEnd r).2 ≤ prepare+core+finish := by
  unfold project
  have base := Nat.add_le_add first round
  cases r.1 with
  | none => exact base.trans (Nat.le_add_right _ _)
  | some cut => exact Nat.add_le_add base (each cut.cut.mask)

abbrev Cutoff := ∀ {n : ℕ}, ℕ → PairFlags n → ℕ → Bits → Read (PhysicalIntegerRounding.Result n × ℕ)

def cutoffObservation {n : ℕ} (r : PhysicalIntegerRounding.Result n × ℕ) : Flags n × Bits := r.1.observe

def Cutoff.Same (left right : Cutoff) : Prop :=
  ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits),
    (left T adj L tape).1.map cutoffObservation = (right T adj L tape).1.map cutoffObservation

def Cutoff.Paid (cutoff : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {n T L B : ℕ} (adj : PairFlags n) (tape : Bits), L.size ≤ B →
    (cutoff T adj L tape).2 ≤ budget n L T+BinaryIntegerCutoff.budget n B

def Cutoff.Accounted (cutoff : Cutoff) : Prop :=
  ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) (out : PhysicalIntegerRounding.Result n × ℕ),
    (cutoff T adj L tape).1=some out → out.1.paid+out.2 ≤ (cutoff T adj L tape).2

private def Accounted {n : ℕ} (r : Read (Result n)) : Prop :=
  ∀ out, r.1=some out → out.cut.paid+out.arithmetic ≤ r.2

private theorem project_accounted {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (work arithmeticBase arithmeticEnd : ℕ) (r : Read (Result m)) (paid : Accounted r) :
    Accounted (project decode work arithmeticBase arithmeticEnd r) := by
  intro out reached
  unfold project at reached ⊢
  dsimp only at reached ⊢
  cases read : r.1 with
  | none => simp only [read,reduceCtorEq] at reached
  | some before =>
    simp only [read,Option.some.injEq] at reached
    obtain rfl := reached
    have safe := paid before read
    change work+before.cut.paid+(decode before.cut.mask).2+(arithmeticBase+before.arithmetic+arithmeticEnd) ≤
      work+arithmeticBase+arithmeticEnd+r.2+(decode before.cut.mask).2
    omega

private def observeResult {n : ℕ} (r : Result n) : Flags n × Bits := r.cut.observe

private theorem project_observe {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (work arithmeticBase arithmeticEnd : ℕ) (r : Read (Result m)) :
    (project decode work arithmeticBase arithmeticEnd r).1.map observeResult =
      (r.1.map observeResult).map (fun (mask,suffix) => ((decode mask).1,suffix)) := by
  simp only [project_value,Option.map_map,Function.comp_def]
  rfl

section Uniform

open EncodedUniformChain EncodedUniformOutput EncodedUniformWeightParameters

abbrev UniformChainBuilder := ∀ {m : ℕ}, Input m → Code → (k : Vector ℕ m) → ℕ → Chain k × ℕ

def UniformChainBuilder.Sound (makeChain : UniformChainBuilder) : Prop :=
  ∀ {m : ℕ} (D : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ),
    (makeChain D average k level).1=materializeWith D average k level

def UniformChainBuilder.Paid (makeChain : UniformChainBuilder) (budget : ℕ → ℕ) : Prop :=
  ∀ {m B : ℕ} (D : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ),
    m≤B → (cloneList k).length≤B → (makeChain D average k level).2≤budget B

private def uniformProject {n : ℕ} (p : Parameters n) (setup : ℕ) (chain : Chain p.counts)
    (round : Cutoff) (T : ℕ) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let cut := round T chain.data.adjacency chain.cutoff tape
  project (originalMaskWithCost chain) (p.work+chain.work+10) setup 6
    (cut.1.map (fun (r,q) => ⟨r,q⟩),cut.2)

def uniformUsingWithBuilder (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let test := BinaryRawRational.le Code.one p.total
  if test.1 then
    let level := BinaryUniformArithmetic.cutoff p.average
    let prepared := makeChain p.ports p.average p.counts level.1
    let result := uniformProject p (ready.2+test.2+level.2) prepared.1 round T tape
    (result.1,result.2+prepared.2)
  else
    let work := p.work+4*n+10
    let paid := ready.2+test.2+6
    (some ⟨⟨Vector.replicate n false,tape,work⟩,paid⟩,work+paid)

def uniformUsing (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (PhysicalBinaryVertexRounding.Result n) :=
  uniformUsingWithBuilder (fun P average k L => (materializeWith P average k L,0)) round T D tape

def uniformUsingWithControl (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (PhysicalBinaryVertexRounding.Result n) :=
  uniformUsingWithBuilder BinaryUniformChainControl.materialize round T D tape

private theorem uniform_builder_charge (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    ∃ fee ≤ budget (6*n),
      uniformUsingWithBuilder makeChain round T D tape =
        ((uniformUsing round T D tape).1,(uniformUsing round T D tape).2+fee) := by
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let level := BinaryUniformArithmetic.cutoff p.average
  unfold uniformUsing uniformUsingWithBuilder
  dsimp only
  split
  next pass =>
    have positive : nontrivial D=true := by
      change (BinaryRawRational.le Code.one ready.1.total).1=true at pass
      rw [BinaryRawRational.le_value,BinaryUniformArithmetic.compute_value] at pass
      exact pass
    have mass : 0<(compute D).total.realValue := by
      rw [compute_total]
      exact lt_of_lt_of_le (by norm_num) ((nontrivial_iff D).mp positive)
    have amount : (cloneList p.counts).length ≤ 6*n := by
      change (cloneList (BinaryUniformArithmetic.compute D).1.counts).length ≤ 6*n
      rw [BinaryUniformArithmetic.compute_value]
      exact expand_size_bound D mass
    let done := makeChain p.ports p.average p.counts level.1
    have paid : done.2≤budget (6*n) :=
      metered p.ports p.average p.counts level.1 (by omega) amount
    refine ⟨done.2,paid,?_⟩
    have same := sound (BinaryUniformArithmetic.compute D).1.ports
      (BinaryUniformArithmetic.compute D).1.average (BinaryUniformArithmetic.compute D).1.counts
      (BinaryUniformArithmetic.cutoff (BinaryUniformArithmetic.compute D).1.average).1
    simp only [same,Nat.add_zero]
    rfl
  next => exact ⟨0,Nat.zero_le _,rfl⟩

def uniform {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  uniformUsing GuardedCutoffWork.runBinary T D tape

theorem uniformUsing_observe (left right : Cutoff) (same : Cutoff.Same left right)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (uniformUsing left T D tape).1.map observeResult = (uniformUsing right T D tape).1.map observeResult := by
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let chain := materializeWith p.ports p.average p.counts (BinaryUniformArithmetic.cutoff p.average).1
  unfold uniformUsing uniformUsingWithBuilder uniformProject
  dsimp only
  split
  · simp only [project_observe]
    congr 1
    simp only [Option.map_map,Function.comp_def,observeResult]
    change (left T chain.data.adjacency chain.cutoff tape).1.map cutoffObservation =
      (right T chain.data.adjacency chain.cutoff tape).1.map cutoffObservation
    exact same T chain.data.adjacency chain.cutoff tape
  · rfl

private theorem uniformUsing_accounted (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (uniformUsing round T D tape) := by
  unfold uniformUsing uniformUsingWithBuilder uniformProject
  dsimp only
  split
  · apply project_accounted
    intro out reached
    obtain ⟨prior,ran,rfl⟩ := Option.map_eq_some_iff.mp reached
    exact paid T _ _ tape prior ran
  · intro out reached
    obtain rfl := Option.some.inj reached
    exact le_rfl

theorem uniform_value {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (uniform T D tape).1=PhysicalBinaryVertexRounding.uniform T D tape := by
  unfold uniform uniformUsing uniformUsingWithBuilder uniformProject PhysicalBinaryVertexRounding.uniform
  dsimp only
  split
  · simp only [project_value,GuardedCutoffWork.binary_value,Option.map_map,Function.comp_def]
  · rfl

theorem uniformUsing_paid (round : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid round budget)
    (p : Polynomial ℕ) (bounds : ∀ n L T, budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (uniformUsing round T D tape).2 ≤ PhysicalVertexRoundingCost.uniformBudget p n T+PhysicalBinaryVertexRounding.uniformBudget n b := by
  let ready := BinaryUniformArithmetic.compute D
  let test := BinaryRawRational.le Code.one ready.1.total
  let level := BinaryUniformArithmetic.cutoff ready.1.average
  let chain := materializeWith ready.1.ports ready.1.average ready.1.counts level.1
  have eq : ready.1=compute D := BinaryUniformArithmetic.compute_value D
  obtain ⟨total,avg,_⟩ := VertexReductionWidths.uniform_fields D fits
  have measured : ready.2 ≤ _ := BinaryUniformArithmetic.compute_paid D fits
  have ht : ready.1.total.Bounded (VertexReductionWidths.uniformWidth n b) := eq.symm ▸ total
  have ha : ready.1.average.Bounded (VertexReductionWidths.uniformWidth n b) := eq.symm ▸ avg
  have cmp : test.2 ≤ _ := BinaryRawRational.le_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) ht
  have k : level.2 ≤ _ := BinaryUniformArithmetic.cutoff_paid ha
  have counted : ready.1.work=(compute D).work := congrArg Parameters.work eq
  unfold uniformUsing uniformUsingWithBuilder uniformProject
  dsimp only
  split
  next pass =>
    have positive : nontrivial D=true := by
      change (BinaryRawRational.le Code.one ready.1.total).1=true at pass
      rw [BinaryRawRational.le_value,eq] at pass
      exact pass
    have mass : 0<(compute D).total.realValue := by
      rw [compute_total]
      exact lt_of_lt_of_le (by norm_num) ((nontrivial_iff D).mp positive)
    let Dimensions (parameters : Parameters n) (k : ℕ) : Prop :=
      let c := materializeWith parameters.ports parameters.average parameters.counts k
      c.cutoff ≤ c.size ∧ c.size ≤ 6*n ∧ c.work ≤ 2160*n^2+351*n+36 ∧
        ∀ mask, (originalMaskWithCost c mask).2 ≤ 120*n^2+224*n+24
    have limits : Dimensions ready.1 level.1 := by
      change Dimensions ready.1 (BinaryUniformArithmetic.cutoff ready.1.average).1
      rw [BinaryUniformArithmetic.cutoff_value,eq]
      exact ⟨(expand_cutoff_bounds D positive).2,expand_size_bound D mass,computed_work_bound D mass,
        computed_originalMask_work D mass⟩
    obtain ⟨inside,dimension,material,unpack⟩ := limits
    change chain.work ≤ 2160*n^2+351*n+36 at material
    change ∀ mask : Flags chain.size, (originalMaskWithCost chain mask).2 ≤ 120*n^2+224*n+24 at unpack
    let cut := round T chain.data.adjacency chain.cutoff tape
    let inner : Read (PhysicalBinaryVertexRounding.Result chain.size) := (cut.1.map (fun (r,q) => ⟨r,q⟩),cut.2)
    have gate : inner.2 ≤ p.eval (6*n+T)+BinaryIntegerCutoff.budget (6*n) (6*n) := by
      have levelBound := (BinaryNaturalOperations.size_le_self chain.cutoff).trans (inside.trans dimension)
      exact (paid (T:=T) chain.data.adjacency tape levelBound).trans
        (Nat.add_le_add ((bounds _ _ _).trans (PhysicalIntegerRoundingCost.eval_mono p (Nat.add_le_add_right dimension T)))
          (BinaryIntegerCutoff.budget_mono dimension (Nat.le_refl _)))
    change (project (originalMaskWithCost chain) (ready.1.work+chain.work+10)
      (ready.2+test.2+level.2) 6 inner).2 ≤ _
    refine (project_paid _ _ _ _ _ (Nat.le_refl _) gate unpack).trans ?_
    rw [counted,compute_work]
    unfold PhysicalVertexRoundingCost.uniformBudget PhysicalBinaryVertexRounding.uniformBudget
    omega
  next =>
    change ready.1.work+4*n+10+(ready.2+test.2+6) ≤ _
    rw [counted,compute_work]
    unfold PhysicalVertexRoundingCost.uniformBudget PhysicalBinaryVertexRounding.uniformBudget
    omega

theorem uniform_paid (p : Polynomial ℕ) (bounds : ∀ n L T, GuardedCutoffWork.budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (uniform T D tape).2 ≤ PhysicalVertexRoundingCost.uniformBudget p n T+PhysicalBinaryVertexRounding.uniformBudget n b :=
  uniformUsing_paid GuardedCutoffWork.runBinary GuardedCutoffWork.budget GuardedCutoffWork.binary_paid p bounds T D fits tape

end Uniform

section Weighted

open EncodedUnitCostPreparation

private abbrev UniformRunner := ∀ {n : ℕ}, ℕ → Input n → Bits → Read (Result n)

private def weightedWithRunner (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (r : Reduction n)
    (paid : ℕ) (tape : Bits) : Read (Result n) :=
  match r.reduced with
  | .zero mask _ =>
      let out := r.prepared.pullbackMaskWithCost mask
      let work := r.work+out.2+5
      (some ⟨⟨out.1,tape,work⟩,paid+4⟩,work+paid+4)
  | .replicated _ counts replica _ =>
      project (r.prepared.pullbackSampleWithCost counts replica) (r.work+5) (paid+4) 0
        (uniformRound T replica.input tape)

private def weightedWith (round : Cutoff) {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ)
    (tape : Bits) : Read (Result n) :=
  weightedWithRunner (fun T D tape => uniformUsing round T D tape) T r paid tape

def weightedUsing (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let prep := BinaryPortPreparation.prepareAndReduce D
  weightedWith round T prep.1 prep.2 tape

def weightedUsingWithBuilder (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let prep := BinaryPortPreparation.prepareAndReduce D
  weightedWithRunner (fun T D tape => uniformUsingWithBuilder makeChain round T D tape) T prep.1 prep.2 tape

def weightedUsingWithControl (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  weightedUsingWithBuilder BinaryUniformChainControl.materialize round T D tape

set_option maxHeartbeats 1200000 in
private theorem weighted_builder_charge (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (monotone : Monotone budget) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    ∃ fee ≤ budget (6*(4*n^2)),
      weightedUsingWithBuilder makeChain round T D tape =
        ((weightedUsing round T D tape).1,(weightedUsing round T D tape).2+fee) := by
  let prep := BinaryPortPreparation.prepareAndReduce D
  let original := prepareAndReduce D
  let pre := build D
  let clone := materialize pre.data pre.data.counts
  have observed : prep.1=original := BinaryPortPreparation.prepareAndReduce_value D
  unfold weightedUsingWithBuilder weightedUsing weightedWith
  change ∃ fee ≤ _, weightedWithRunner (fun T D tape => uniformUsingWithBuilder makeChain round T D tape) T prep.1 prep.2 tape =
    ((weightedWithRunner (fun T D tape => uniformUsing round T D tape) T prep.1 prep.2 tape).1,
     (weightedWithRunner (fun T D tape => uniformUsing round T D tape) T prep.1 prep.2 tape).2+fee)
  rw [observed]
  unfold weightedWithRunner
  rw [show original.reduced=pre.data.reduce from rfl]
  by_cases zero : pre.data.totals.objective.num=0
  · rw [Input.reduce_zero _ zero]
    exact ⟨0,Nat.zero_le _,rfl⟩
  · rw [Input.reduce_positive _ zero]
    have pos : 0<n := by
      by_contra empty
      obtain rfl : n=0 := by omega
      exact zero (empty_objective_zero D)
    have dimension := build_clone_count D pos zero
    obtain ⟨fee,bound,same⟩ := uniform_builder_charge makeChain budget sound metered round T clone.input tape
    let decode := pre.pullbackSampleWithCost pre.data.counts clone
    let projectResult := project decode (original.work+5) (prep.2+4) 0
    exact ⟨fee,bound.trans (monotone (Nat.mul_le_mul_left 6 dimension)),
      (congrArg projectResult same).trans (project_add_cost _ _ _ _ _ _)⟩

def weighted {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  weightedUsing GuardedCutoffWork.runBinary T D tape

theorem weightedUsing_observe (left right : Cutoff) (same : Cutoff.Same left right)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (weightedUsing left T D tape).1.map observeResult = (weightedUsing right T D tape).1.map observeResult := by
  unfold weightedUsing weightedWith weightedWithRunner
  dsimp only
  split
  · rfl
  · simp only [project_observe,uniformUsing_observe left right same]

private theorem weightedUsing_accounted (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (weightedUsing round T D tape) := by
  unfold weightedUsing weightedWith weightedWithRunner
  dsimp only
  split
  · intro out reached
    obtain rfl := Option.some.inj reached
    exact (Nat.add_assoc _ _ _).ge
  · exact project_accounted _ _ _ _ _ (uniformUsing_accounted round paid T _ tape)

theorem weighted_value {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (weighted T D tape).1=PhysicalBinaryVertexRounding.weighted T D tape := by
  let r := (BinaryPortPreparation.prepareAndReduce D).1
  let work := (BinaryPortPreparation.prepareAndReduce D).2
  change (weightedWith GuardedCutoffWork.runBinary T r work tape).1=(match r.reduced with
    | .zero mask _ =>
        let out := r.prepared.pullbackMaskWithCost mask
        some ⟨⟨out.1,tape,r.work+out.2+5⟩,work+4⟩
    | .replicated _ counts replica _ =>
        (PhysicalBinaryVertexRounding.uniform T replica.input tape).map (fun out =>
          ⟨PhysicalVertexRounding.project (r.prepared.pullbackSampleWithCost counts replica) (r.work+5) out.cut,
            work+4+out.arithmetic⟩))
  unfold weightedWith weightedWithRunner
  cases r.reduced with
  | zero mask work => rfl
  | replicated qs counts replica work =>
      simp only [project_value,Nat.add_zero]
      rw [show (uniformUsing GuardedCutoffWork.runBinary T replica.input tape).1 = _ from
        uniform_value T replica.input tape]

set_option maxHeartbeats 1200000 in
theorem weightedUsing_paid (round : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid round budget)
    (p : Polynomial ℕ) (bounds : ∀ n L T, budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (weightedUsing round T D tape).2 ≤ PhysicalVertexRoundingCost.weightedBudget p n T+PhysicalBinaryVertexRounding.weightedBudget n b := by
  let prep := BinaryPortPreparation.prepareAndReduce D
  let original := prepareAndReduce D
  let pre := build D
  let clone := materialize pre.data pre.data.counts
  have observed : prep.1=original := BinaryPortPreparation.prepareAndReduce_value D
  have arithmetic : prep.2 ≤ _ := BinaryPortPreparation.prepareAndReduce_paid D fits
  have entrance : original.work ≤ _ := prepareAndReduce_work D
  change (weightedWith round T prep.1 prep.2 tape).2 ≤ _
  rw [observed]
  unfold weightedWith weightedWithRunner
  rw [show original.reduced=pre.data.reduce from rfl]
  by_cases zero : pre.data.totals.objective.num=0
  · rw [Input.reduce_zero _ zero]
    have unpack := pullback_work_bound D pre.data.zeroMask
    change (pre.pullbackMaskWithCost pre.data.zeroMask).2 ≤ 60*n^2+62*n+10 at unpack
    change original.work+(pre.pullbackMaskWithCost pre.data.zeroMask).2+5+prep.2+4 ≤ _
    unfold PhysicalVertexRoundingCost.weightedBudget PhysicalBinaryVertexRounding.weightedBudget
    omega
  · rw [Input.reduce_positive _ zero]
    have pos : 0<n := by
      by_contra empty
      obtain rfl : n=0 := by omega
      exact zero (empty_objective_zero D)
    let decode := pre.pullbackSampleWithCost pre.data.counts clone
    have dimension := build_clone_count D pos zero
    have inner := (uniformUsing_paid round budget paid p bounds T clone.input (VertexReductionWidths.replica_fields D fits) tape).trans
      (Nat.add_le_add (PhysicalVertexRoundingCost.uniformBudget_mono p dimension T)
        (PhysicalBinaryVertexRounding.uniformBudget_mono dimension (Nat.le_refl _)))
    have unpack (mask : Flags (cloneList pre.data.counts).length) :
        (decode mask).2 ≤ 108*n^3+116*n^2+122*n+24 := pullbackSample_work_bound D pos zero mask
    change (project decode (original.work+5) (prep.2+4) 0 (uniformUsing round T clone.input tape)).2 ≤ _
    refine (project_paid _ _ _ _ _ (Nat.le_refl _) inner unpack).trans ?_
    unfold PhysicalVertexRoundingCost.weightedBudget PhysicalBinaryVertexRounding.weightedBudget
    omega

theorem weighted_paid (p : Polynomial ℕ) (bounds : ∀ n L T, GuardedCutoffWork.budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (weighted T D tape).2 ≤ PhysicalVertexRoundingCost.weightedBudget p n T+PhysicalBinaryVertexRounding.weightedBudget n b :=
  weightedUsing_paid GuardedCutoffWork.runBinary GuardedCutoffWork.budget GuardedCutoffWork.binary_paid p bounds T D fits tape

end Weighted

section Size

open EncodedHeavyVertexPreparation EncodedCubeRootThreshold

def sizeUsing (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let p := BinaryHeavyPreparation.prepare D
  project (combinedMaskWithCost p.1.1) (p.1.2+5) (p.2+4) 0 (weightedUsing round T p.1.1.data tape)

def sizeUsingWithBuilder (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let p := BinaryHeavyPreparation.prepare D
  project (combinedMaskWithCost p.1.1) (p.1.2+5) (p.2+4) 0 (weightedUsingWithBuilder makeChain round T p.1.1.data tape)

def sizeUsingWithControl (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  sizeUsingWithBuilder BinaryUniformChainControl.materialize round T D tape

attribute [local irreducible] BinaryHeavyPreparation.prepare in
private theorem size_builder_charge (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (monotone : Monotone budget) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    ∃ fee ≤ budget (6*(4*n^2)),
      sizeUsingWithBuilder makeChain round T D tape = ((sizeUsing round T D tape).1,(sizeUsing round T D tape).2+fee) := by
  let prep := BinaryHeavyPreparation.prepare D
  have same : prep.1=prepare D := BinaryHeavyPreparation.prepare_value D
  have small : prep.1.1.size ≤ n := same.symm ▸ build_size_le D (threshold n)
  obtain ⟨fee,bound,read⟩ := weighted_builder_charge makeChain budget sound metered monotone round T prep.1.1.data tape
  have dimension : 6*(4*prep.1.1.size^2) ≤ 6*(4*n^2) := by gcongr
  let projectResult := project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0
  exact ⟨fee,bound.trans (monotone dimension),
    (congrArg projectResult read).trans (project_add_cost _ _ _ _ _ _)⟩

def size {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  sizeUsing GuardedCutoffWork.runBinary T D tape

theorem sizeUsing_observe (left right : Cutoff) (same : Cutoff.Same left right)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (sizeUsing left T D tape).1.map observeResult = (sizeUsing right T D tape).1.map observeResult := by
  simp only [sizeUsing,project_observe,weightedUsing_observe left right same]

private theorem sizeUsing_accounted (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (sizeUsing round T D tape) := by
  unfold sizeUsing
  exact project_accounted _ _ _ _ _ (weightedUsing_accounted round paid T _ tape)

attribute [local irreducible] BinaryHeavyPreparation.prepare PhysicalBinaryVertexRounding.weighted in
set_option maxHeartbeats 1000000 in
theorem size_value {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (size T D tape).1=PhysicalBinaryVertexRounding.size T D tape := by
  let prep := BinaryHeavyPreparation.prepare D
  change (project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0
    (weighted T prep.1.1.data tape)).1= _
  rw [project_value,weighted_value,PhysicalBinaryVertexRounding.size]
  simp only [Nat.add_zero]
  rfl

set_option maxHeartbeats 1000000 in
theorem sizeUsing_paid (round : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid round budget)
    (p : Polynomial ℕ) (bounds : ∀ n L T, budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (sizeUsing round T D tape).2 ≤ PhysicalVertexRoundingCost.sizeBudget p n T+PhysicalBinaryVertexRounding.sizeBudget n b := by
  let prep := BinaryHeavyPreparation.prepare D
  have same : prep.1=prepare D := BinaryHeavyPreparation.prepare_value D
  have fields : InputFits prep.1.1.data (b+1) := same.symm ▸ VertexReductionWidths.heavy_fields D fits
  have small : prep.1.1.size ≤ n := same.symm ▸ build_size_le D (threshold n)
  have arithmetic : prep.2 ≤ _ := BinaryHeavyPreparation.prepare_paid D fits
  have entrance : prep.1.2 ≤ _ := same.symm ▸ prepare_work D
  have unpack : ∀ mask : Flags prep.1.1.size, (combinedMaskWithCost prep.1.1 mask).2 ≤ 20*n^2+66*n+36 := by
    rw [same]
    exact build_combinedMask_work D (threshold n)
  have inner := (weightedUsing_paid round budget paid p bounds T _ fields tape).trans
    (Nat.add_le_add (PhysicalVertexRoundingCost.weightedBudget_mono p small T)
      (PhysicalBinaryVertexRounding.weightedBudget_mono small (Nat.le_refl _)))
  change (project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0 (weightedUsing round T prep.1.1.data tape)).2 ≤ _
  refine (project_paid _ _ _ _ _ (Nat.le_refl _) inner unpack).trans ?_
  unfold PhysicalVertexRoundingCost.sizeBudget PhysicalBinaryVertexRounding.sizeBudget
  omega

theorem size_paid (p : Polynomial ℕ) (bounds : ∀ n L T, GuardedCutoffWork.budget n L T ≤ p.eval (n+T))
    {n b : ℕ} (T : ℕ) (D : Input n) (fits : InputFits D b) (tape : Bits) :
    (size T D tape).2 ≤ PhysicalVertexRoundingCost.sizeBudget p n T+PhysicalBinaryVertexRounding.sizeBudget n b :=
  sizeUsing_paid GuardedCutoffWork.runBinary GuardedCutoffWork.budget GuardedCutoffWork.binary_paid p bounds T D fits tape

end Size

open PhysicalBinaryVertexRounding.Result (charge)

def runnerUsing (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n)
    (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let r := match mode with
    | .mass => weightedUsing round T D tape
    | .size => sizeUsing round T D tape
  (r.1.map charge,r.2)

def runnerUsingWithBuilder (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n)
    (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let r := match mode with
    | .mass => weightedUsingWithBuilder makeChain round T D tape
    | .size => sizeUsingWithBuilder makeChain round T D tape
  (r.1.map charge,r.2)

section ClosedPreparation

open EncodedUnitCostPreparation EncodedHeavyVertexPreparation

private theorem project_work_replace {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (before after first last : ℕ) (r : Read (Result m)) :
    (project decode after first last r).1.map observeResult=(project decode before first last r).1.map observeResult ∧
      (project decode after first last r).2+before=(project decode before first last r).2+after := by
  refine ⟨by simp only [project_observe],?_⟩
  unfold project
  cases r.1 <;> dsimp only <;> omega

private theorem project_refines {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (work first last : ℕ) (new old : Read (Result m)) {fee : ℕ}
    (same : new.1.map observeResult=old.1.map observeResult) (paid : new.2 ≤ old.2+fee) :
    (project decode work first last new).1.map observeResult=(project decode work first last old).1.map observeResult ∧
      (project decode work first last new).2 ≤ (project decode work first last old).2+fee := by
  refine ⟨by simp only [project_observe,same],?_⟩
  unfold project
  cases newCase : new.1 with
  | none =>
    cases oldCase : old.1 with
    | none => dsimp only; omega
    | some oldResult => simp [newCase,oldCase] at same
  | some newResult =>
    cases oldCase : old.1 with
    | none => simp [newCase,oldCase] at same
    | some oldResult =>
      have mask : newResult.cut.mask=oldResult.cut.mask := congrArg Prod.fst
        (by simpa only [newCase,oldCase,Option.map_some,Option.some.injEq] using same :
          observeResult newResult=observeResult oldResult)
      dsimp only
      rw [mask]
      omega

private theorem mask_preparation_work {n : ℕ} (prepared : Prepared n) (work : ℕ)
    (mask : Flags prepared.size) :
    ({prepared with work := work} : Prepared n).pullbackMaskWithCost mask = prepared.pullbackMaskWithCost mask := by
  have scan (v : Fin n) (indices : List (Fin prepared.size)) :
      ({prepared with work := work} : Prepared n).coreScan mask v indices = prepared.coreScan mask v indices := by
    induction indices with
    | nil => rfl
    | cons i rest ih => simp only [Prepared.coreScan,ih]
  simp only [Prepared.pullbackMaskWithCost,Prepared.pullbackMask,scan]

private theorem sample_preparation_work {n : ℕ} (prepared : Prepared n) (work : ℕ)
    (counts : Vector ℕ prepared.size) (replica : Replica counts) (mask : Flags (cloneList counts).length) :
    ({prepared with work := work} : Prepared n).pullbackSampleWithCost counts replica mask =
      prepared.pullbackSampleWithCost counts replica mask := by
  simp only [Prepared.pullbackSampleWithCost,mask_preparation_work prepared]

private theorem weighted_preparation_work {n : ℕ} (uniformRound : UniformRunner) (T : ℕ)
    (r : Reduction n) (before fee : ℕ) (tape : Bits) :
    let next := weightedWithRunner uniformRound T (r.withPreparationWork before) fee tape
    let old := weightedWithRunner uniformRound T r fee tape
    next.1.map observeResult=old.1.map observeResult ∧ next.2+r.prepared.work=old.2+before := by
  rcases r with ⟨⟨m,ports,D,prior⟩,reduced⟩
  let prepared : Prepared n := ⟨m,ports,D,prior⟩
  cases reduced with
  | zero mask base =>
    have same := mask_preparation_work prepared before mask
    dsimp only [weightedWithRunner,Reduction.withPreparationWork,Reduction.work]
    rw [same]
    exact ⟨rfl,by dsimp only [prepared]; omega⟩
  | replicated weights counts replica base =>
    have same := fun mask => sample_preparation_work prepared before counts replica mask
    have decoders := funext same
    dsimp only [weightedWithRunner,Reduction.withPreparationWork,Reduction.work]
    rw [decoders]
    let component := (Input.Result.replicated weights counts replica base).work
    have after := project_work_replace (prepared.pullbackSampleWithCost counts replica)
      (prior+component+4+5) (before+component+4+5) (fee+4) 0 (uniformRound T replica.input tape)
    refine ⟨after.1,?_⟩
    have work := after.2
    change (project (prepared.pullbackSampleWithCost counts replica)
      (before+component+4+5) (fee+4) 0 (uniformRound T replica.input tape)).2+prior =
      (project (prepared.pullbackSampleWithCost counts replica)
      (prior+component+4+5) (fee+4) 0 (uniformRound T replica.input tape)).2+before
    omega

private def weightedClosed (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryPortPreparation.prepareAndReduceClosed D
  weightedWithRunner uniformRound T prep.1 prep.2 tape

private theorem weightedClosed_refines (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let prep := BinaryPortPreparation.prepareAndReduce D
    let original := weightedWithRunner uniformRound T prep.1 prep.2 tape
    let updated := weightedClosed uniformRound T D tape
    updated.1.map observeResult=original.1.map observeResult ∧ updated.2 ≤ original.2+ClosedShortcutMatrix.budget (3*n) := by
  obtain ⟨prepared,binary,_⟩ := BinaryPortPreparation.prepareAndReduceClosed_refines D
  have paid := (BinaryPortPreparation.buildClosed_refines D).2.2
  let old := BinaryPortPreparation.prepareAndReduce D
  let newWork := (BinaryPortPreparation.buildClosed D).1.work
  have replace := weighted_preparation_work uniformRound T old.1 newWork old.2 tape
  have oldWork : old.1.prepared.work=(BinaryPortPreparation.build D).1.work := rfl
  change (weightedClosed uniformRound T D tape).1.map observeResult=
    (weightedWithRunner uniformRound T old.1 old.2 tape).1.map observeResult ∧
    (weightedClosed uniformRound T D tape).2 ≤
      (weightedWithRunner uniformRound T old.1 old.2 tape).2+ClosedShortcutMatrix.budget (3*n)
  unfold weightedClosed
  dsimp only
  rw [prepared,binary]
  refine ⟨replace.1,?_⟩
  let oldRun := weightedWithRunner uniformRound T old.1 old.2 tape
  let newRun := weightedWithRunner uniformRound T (old.1.withPreparationWork newWork) old.2 tape
  change newRun.2 ≤ oldRun.2+ClosedShortcutMatrix.budget (3*n)
  have eq : newRun.2+(BinaryPortPreparation.build D).1.work=oldRun.2+newWork := by
    simpa only [oldWork] using replace.2
  change newWork ≤ _ at paid
  omega

private theorem weightedClosed_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (weightedClosed uniformRound T D tape) := by
  unfold weightedClosed weightedWithRunner
  dsimp only
  split
  · intro out reached
    obtain rfl := Option.some.inj reached
    exact (Nat.add_assoc _ _ _).ge
  · exact project_accounted _ _ _ _ _ (accounted T _ tape)

private def sizeClosed (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryHeavyPreparation.prepare D
  project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0 (weightedClosed uniformRound T prep.1.1.data tape)

private theorem sizeClosed_refines (makeChain : UniformChainBuilder) (round : Cutoff)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let next := sizeClosed (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape
    let old := sizeUsingWithBuilder makeChain round T D tape
    next.1.map observeResult=old.1.map observeResult ∧ next.2 ≤ old.2+ClosedShortcutMatrix.budget (3*n) := by
  let p := BinaryHeavyPreparation.prepare D
  let uniform : UniformRunner := fun t P bits => uniformUsingWithBuilder makeChain round t P bits
  have size : p.1.1.size ≤ n :=
    (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
      (EncodedCubeRootThreshold.threshold n)
  have width := ClosedShortcutMatrix.budget_mono (Nat.mul_le_mul_left 3 size)
  have compared := weightedClosed_refines uniform T p.1.1.data tape
  exact project_refines _ _ _ _ _ _ compared.1 (compared.2.trans (Nat.add_le_add_left width _))

def runnerUsingClosed (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  let r := match mode with
    | .mass => weightedClosed uniform T D tape
    | .size => sizeClosed uniform T D tape
  (r.1.map charge,r.2)

theorem runnerUsingClosed_refines (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let next := runnerUsingClosed makeChain round mode T D tape
    let old := runnerUsingWithBuilder makeChain round mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=old.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ old.2+ClosedShortcutMatrix.budget (3*n) := by
  cases mode with
  | mass =>
    simp only [runnerUsingClosed,runnerUsingWithBuilder,Option.map_map]
    exact weightedClosed_refines (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape
  | size =>
    simp only [runnerUsingClosed,runnerUsingWithBuilder,Option.map_map]
    exact sizeClosed_refines makeChain round T D tape

theorem runnerUsingClosed_accounted (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (round : Cutoff) (paid : Cutoff.Accounted round) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : PhysicalIntegerRounding.Result n} (reached : (runnerUsingClosed makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingClosed makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  have account (m : ℕ) (t : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform t P bits) := by
    obtain ⟨extra,_,same⟩ := uniform_builder_charge makeChain budget sound metered round t P bits
    change Accounted (uniformUsingWithBuilder makeChain round t P bits)
    rw [same]
    intro result reached
    exact (uniformUsing_accounted round paid t P bits result reached).trans (Nat.le_add_right _ _)
  have transfer {r : Read (Result n)} (work : Accounted r) (found : r.1.map charge=some out) : out.paid ≤ r.2 := by
    obtain ⟨answer,ran,rfl⟩ := Option.map_eq_some_iff.mp found
    exact work answer ran
  cases mode with
  | mass =>
    simp only [runnerUsingClosed] at reached ⊢
    exact transfer (weightedClosed_accounted uniform (account _) T D tape) reached
  | size =>
    simp only [runnerUsingClosed,sizeClosed] at reached ⊢
    exact transfer (project_accounted _ _ _ _ _ (weightedClosed_accounted uniform (account _) _ _ _)) reached

end ClosedPreparation

def runnerUsingWithControl (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n)
    (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  runnerUsingWithBuilder BinaryUniformChainControl.materialize round mode T D tape

attribute [local irreducible] weightedUsing weightedUsingWithBuilder sizeUsing sizeUsingWithBuilder in
theorem runner_builder_charge (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (monotone : Monotone budget) (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) : ∃ fee ≤ budget (6*(4*n^2)),
      runnerUsingWithBuilder makeChain round mode T D tape = ((runnerUsing round mode T D tape).1,
        (runnerUsing round mode T D tape).2+fee) := by
  let result := fun r : Read (Result n) => (r.1.map charge,r.2)
  cases mode with
  | mass =>
      obtain ⟨fee,bound,same⟩ := weighted_builder_charge makeChain budget sound metered monotone round T D tape
      exact ⟨fee,bound,congrArg result same⟩
  | size =>
      obtain ⟨fee,bound,same⟩ := size_builder_charge makeChain budget sound metered monotone round T D tape
      exact ⟨fee,bound,congrArg result same⟩

theorem runner_control_charge (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) : ∃ fee ≤ BinaryUniformChainControl.budget (6*(4*n^2)),
      runnerUsingWithControl round mode T D tape = ((runnerUsing round mode T D tape).1,
        (runnerUsing round mode T D tape).2+fee) :=
  runner_builder_charge BinaryUniformChainControl.materialize BinaryUniformChainControl.budget
    BinaryUniformChainControl.materialize_value BinaryUniformChainControl.materialize_paid
    (fun _ _ le => BinaryUniformChainControl.budget_mono le) round mode T D tape

def runner {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    Read (PhysicalIntegerRounding.Result n) :=
  runnerUsing GuardedCutoffWork.runBinary mode T D tape

theorem runnerUsing_observe (left right : Cutoff) (same : Cutoff.Same left right)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    (runnerUsing left mode T D tape).1.map PhysicalIntegerRounding.Result.observe =
      (runnerUsing right mode T D tape).1.map PhysicalIntegerRounding.Result.observe := by
  cases mode with
  | mass =>
      simp only [runnerUsing,Option.map_map]
      exact weightedUsing_observe left right same T D tape
  | size =>
      simp only [runnerUsing,Option.map_map]
      exact sizeUsing_observe left right same T D tape

attribute [local irreducible] weightedUsing sizeUsing in
theorem runnerUsing_result_paid (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : PhysicalIntegerRounding.Result n} (reached : (runnerUsing round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsing round mode T D tape).2 := by
  have transfer {r : Read (Result n)} (work : Accounted r) (found : r.1.map charge=some out) : out.paid ≤ r.2 := by
    obtain ⟨answer,ran,rfl⟩ := Option.map_eq_some_iff.mp found
    exact work answer ran
  cases mode with
  | mass =>
      simp only [runnerUsing] at reached ⊢
      exact transfer (weightedUsing_accounted round paid T D tape) reached
  | size =>
      simp only [runnerUsing] at reached ⊢
      exact transfer (sizeUsing_accounted round paid T D tape) reached

theorem runner_value {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    (runner mode T D tape).1=PhysicalAmplifiedBinaryVertex.runner mode T D tape := by
  cases mode with
  | mass =>
      have same := weighted_value T D tape
      rw [weighted] at same
      simp only [runner,runnerUsing,PhysicalAmplifiedBinaryVertex.runner,same]
  | size =>
      have same := size_value T D tape
      rw [size] at same
      simp only [runner,runnerUsing,PhysicalAmplifiedBinaryVertex.runner,same]

end DirectedFlowCutGap.PaidVertexRounding
