import DirectedFlowCutGap.GuardedCutoffWork
import DirectedFlowCutGap.PhysicalAmplifiedBinaryVertex
import DirectedFlowCutGap.BinaryUniformChainControl
import DirectedFlowCutGap.MeasuredFinalPullbacks
import DirectedFlowCutGap.AddressedProjectionPullbacks
import DirectedFlowCutGap.AddressedFinalPullbacks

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

private def projectWithWork {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last : ℕ) (input : Read (Result m)) : Read (Result n) :=
  match input.1 with
  | none => (none,work+first+last+input.2)
  | some out =>
      let decoded := decode out.cut.mask
      let base := work+first+last+input.2
      (some ⟨PhysicalVertexRounding.project (fun _ => decoded.1) work out.cut,
        first+out.arithmetic+last⟩,base+decoded.1.2+decoded.2)

private theorem projectWithWork_charge {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (measure : Flags m → (Flags n × ℕ) × ℕ) (work first last bound : ℕ)
    (input : Read (Result m)) (value : ∀ mask, (measure mask).1=decode mask)
    (paid : ∀ mask, (measure mask).2 ≤ bound) :
    let old := project decode work first last input
    ∃ fee ≤ bound, projectWithWork measure work first last input=(old.1,old.2+fee) := by
  dsimp only
  unfold projectWithWork project
  cases found : input.1 with
  | none => exact ⟨0,Nat.zero_le _,rfl⟩
  | some out =>
    refine ⟨(measure out.cut.mask).2,paid out.cut.mask,?_⟩
    simp only [PhysicalVertexRounding.project,value]

private theorem projectWithWork_add_cost {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last : ℕ) (run : Read (Result m)) (fee : ℕ) :
    projectWithWork decode work first last (run.1,run.2+fee)=
      ((projectWithWork decode work first last run).1,(projectWithWork decode work first last run).2+fee) := by
  unfold projectWithWork
  cases run.1 <;> simp only [Nat.add_comm,Nat.add_left_comm]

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

private def uniformProjectMeasured {n : ℕ} (p : Parameters n) (setup : ℕ) (chain : Chain p.counts)
    (round : Cutoff) (T : ℕ) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let cut := round T chain.data.adjacency chain.cutoff tape
  projectWithWork (MeasuredFinalPullbacks.chain chain) (p.work+chain.work+10) setup 6
    (cut.1.map (fun (r,q) => ⟨r,q⟩),cut.2)

private theorem uniformProjectMeasured_charge {n : ℕ} (p : Parameters n) (setup : ℕ) (chain : Chain p.counts)
    (round : Cutoff) (T : ℕ) (tape : Bits) (size : chain.size ≤ 6*n) :
    let prior := uniformProject p setup chain round T tape
    ∃ fee ≤ MeasuredFinalPullbacks.uniformBudget n,
      uniformProjectMeasured p setup chain round T tape=(prior.1,prior.2+fee) := by
  have bound := MeasuredFinalPullbacks.chainBudget_mono (n:=n) le_rfl size
  exact projectWithWork_charge _ _ _ _ _ _ _ (MeasuredFinalPullbacks.chain_value chain)
    (fun mask => (MeasuredFinalPullbacks.chain_paid chain mask).trans bound)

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

private def uniformUsingMeasuredProjection (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let test := BinaryRawRational.le Code.one p.total
  if test.1 then
    let level := BinaryUniformArithmetic.cutoff p.average
    let prepared := makeChain p.ports p.average p.counts level.1
    let result := uniformProjectMeasured p (ready.2+test.2+level.2) prepared.1 round T tape
    (result.1,result.2+prepared.2)
  else
    let work := p.work+4*n+10
    let paid := ready.2+test.2+6
    (some ⟨⟨Vector.replicate n false,tape,work⟩,paid⟩,work+paid)

private theorem uniformUsingMeasuredProjection_charge (makeChain : UniformChainBuilder)
    (sound : UniformChainBuilder.Sound makeChain) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := uniformUsingWithBuilder makeChain round T D tape
    ∃ fee ≤ MeasuredFinalPullbacks.uniformBudget n,
      uniformUsingMeasuredProjection makeChain round T D tape=(prior.1,prior.2+fee) := by
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let test := BinaryRawRational.le Code.one p.total
  let level := BinaryUniformArithmetic.cutoff p.average
  unfold uniformUsingWithBuilder uniformUsingMeasuredProjection
  dsimp only
  split
  next pass =>
    have positive : nontrivial D=true := by
      change test.1=true at pass
      unfold test p ready at pass
      rw [BinaryRawRational.le_value,BinaryUniformArithmetic.compute_value] at pass
      exact pass
    have mass : 0<(compute D).total.realValue := by
      rw [compute_total]
      exact lt_of_lt_of_le (by norm_num) ((nontrivial_iff D).mp positive)
    let done := makeChain p.ports p.average p.counts level.1
    have size : done.1.size ≤ 6*n := by
      change (makeChain p.ports p.average p.counts level.1).1.size ≤ 6*n
      rw [sound]
      dsimp only [p,ready,level]
      rw [BinaryUniformArithmetic.compute_value,BinaryUniformArithmetic.cutoff_value]
      exact expand_size_bound D mass
    let setup := ready.2+test.2+level.2
    let prior := uniformProject p setup done.1 round T tape
    let next := uniformProjectMeasured p setup done.1 round T tape
    obtain ⟨fee,paid,same⟩ := uniformProjectMeasured_charge p setup done.1 round T tape size
    refine ⟨fee,paid,?_⟩
    change (next.1,next.2+done.2)=(prior.1,prior.2+done.2+fee)
    change next=(prior.1,prior.2+fee) at same
    rw [same]
    simp only [Nat.add_right_comm]
  next => exact ⟨0,Nat.zero_le _,rfl⟩

private theorem uniformUsingMeasuredProjection_builder_refines (makeChain reference : UniformChainBuilder)
    (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain) (priorSound : UniformChainBuilder.Sound reference)
    (metered : UniformChainBuilder.Paid makeChain budget) (round : Cutoff)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let next := uniformUsingMeasuredProjection makeChain round T D tape
    let prior := uniformUsingMeasuredProjection reference round T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+budget (6*n) := by
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let level := BinaryUniformArithmetic.cutoff p.average
  unfold uniformUsingMeasuredProjection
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
    have paid := metered p.ports p.average p.counts level.1 (show 3*n ≤ 6*n by omega) amount
    have same := (sound p.ports p.average p.counts level.1).trans
      (priorSound p.ports p.average p.counts level.1).symm
    let next := makeChain p.ports p.average p.counts level.1
    let prior := reference p.ports p.average p.counts level.1
    let setup := ready.2+(BinaryRawRational.le Code.one p.total).2+level.2
    change (uniformProjectMeasured p setup next.1 round T tape).1=
      (uniformProjectMeasured p setup prior.1 round T tape).1 ∧
      (uniformProjectMeasured p setup next.1 round T tape).2+next.2 ≤
        (uniformProjectMeasured p setup prior.1 round T tape).2+prior.2+budget (6*n)
    change next.1=prior.1 at same
    rw [same]
    exact ⟨rfl,(Nat.add_le_add_left (paid.trans (Nat.le_add_left _ prior.2)) _).trans_eq (Nat.add_assoc _ _ _).symm⟩
  next => exact ⟨rfl,Nat.le_add_right _ _⟩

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

private theorem projectWithWork_observe {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last : ℕ) (r : Read (Result m)) :
    (projectWithWork decode work first last r).1.map observeResult=
      (r.1.map observeResult).map (fun (mask,suffix) => ((decode mask).1.1,suffix)) := by
  unfold projectWithWork
  cases r.1 <;> rfl

private theorem projectWithWork_cost {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (before after priorFee newFee last : ℕ) (r : Read (Result m)) :
    (projectWithWork decode after newFee last r).1.map observeResult=
      (projectWithWork decode before priorFee last r).1.map observeResult ∧
    (projectWithWork decode after newFee last r).2+before+priorFee=
      (projectWithWork decode before priorFee last r).2+after+newFee := by
  refine ⟨by simp only [projectWithWork_observe],?_⟩
  unfold projectWithWork
  cases r.1 <;> dsimp only <;> omega

private theorem projectWithWork_refines {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last : ℕ) (new old : Read (Result m)) {fee : ℕ}
    (same : new.1.map observeResult=old.1.map observeResult) (paid : new.2 ≤ old.2+fee) :
    (projectWithWork decode work first last new).1.map observeResult=
      (projectWithWork decode work first last old).1.map observeResult ∧
    (projectWithWork decode work first last new).2 ≤ (projectWithWork decode work first last old).2+fee := by
  refine ⟨by simp only [projectWithWork_observe,same],?_⟩
  unfold projectWithWork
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

private theorem projectWithWork_accounted {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last : ℕ) (r : Read (Result m)) (paid : Accounted r) :
    Accounted (projectWithWork decode work first last r) := by
  intro out reached
  unfold projectWithWork at reached ⊢
  cases ran : r.1 with
  | none => simp only [ran,reduceCtorEq] at reached
  | some prior =>
    simp only [ran,Option.some.injEq] at reached
    subst out
    have charged := paid prior ran
    change work+prior.cut.paid+(decode prior.cut.mask).1.2+(first+prior.arithmetic+last) ≤
      work+first+last+r.2+(decode prior.cut.mask).1.2+(decode prior.cut.mask).2
    omega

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

private theorem weighted_record_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ) (tape : Bits) :
    Accounted (weightedWithRunner uniformRound T r paid tape) := by
  unfold weightedWithRunner
  dsimp only
  split
  · intro out reached
    obtain rfl := Option.some.inj reached
    exact (Nat.add_assoc _ _ _).ge
  · exact project_accounted _ _ _ _ _ (accounted T _ tape)

private theorem weightedClosed_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (weightedClosed uniformRound T D tape) :=
  weighted_record_accounted uniformRound accounted T (BinaryPortPreparation.prepareAndReduceClosed D).1
    (BinaryPortPreparation.prepareAndReduceClosed D).2 tape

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

private theorem uniformWithBuilder_accounted (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (round : Cutoff) (paid : Cutoff.Accounted round) {n : ℕ}
    (T : ℕ) (D : Input n) (tape : Bits) : Accounted (uniformUsingWithBuilder makeChain round T D tape) := by
  obtain ⟨extra,_,same⟩ := uniform_builder_charge makeChain budget sound metered round T D tape
  rw [same]
  intro result reached
  exact (uniformUsing_accounted round paid T D tape result reached).trans (Nat.le_add_right _ _)

private theorem charge_accounted {n : ℕ} {out : PhysicalIntegerRounding.Result n}
    {r : Read (Result n)} (work : Accounted r) (found : r.1.map charge=some out) : out.paid ≤ r.2 := by
  obtain ⟨answer,ran,rfl⟩ := Option.map_eq_some_iff.mp found
  exact work answer ran

theorem runnerUsingClosed_accounted (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (round : Cutoff) (paid : Cutoff.Accounted round) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : PhysicalIntegerRounding.Result n} (reached : (runnerUsingClosed makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingClosed makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  have account {m : ℕ} (t : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform t P bits) :=
    uniformWithBuilder_accounted makeChain budget sound metered round paid t P bits
  cases mode with
  | mass =>
    simp only [runnerUsingClosed] at reached ⊢
    exact charge_accounted (weightedClosed_accounted uniform account T D tape) reached
  | size =>
    simp only [runnerUsingClosed,sizeClosed] at reached ⊢
    exact charge_accounted (project_accounted _ _ _ _ _ (weightedClosed_accounted uniform account _ _ _)) reached

private theorem project_extra_arithmetic {n m : ℕ} (decode : Flags m → Flags n × ℕ)
    (work before after extra : ℕ) (result : Read (Result m)) :
    (project decode work (before+extra) after result).1.map observeResult=
      (project decode work before after result).1.map observeResult ∧
    (project decode work (before+extra) after result).2=(project decode work before after result).2+extra := by
  refine ⟨by simp only [project_observe],?_⟩
  unfold project
  cases result.1 <;> dsimp only <;> omega

private theorem weighted_extra_arithmetic {n : ℕ} (uniformRound : UniformRunner) (T : ℕ)
    (r : Reduction n) (paid extra : ℕ) (tape : Bits) :
    let old := weightedWithRunner uniformRound T r paid tape
    let next := weightedWithRunner uniformRound T r (paid+extra) tape
    next.1.map observeResult=old.1.map observeResult ∧ next.2=old.2+extra := by
  dsimp only
  unfold weightedWithRunner
  cases r.reduced with
  | zero mask base =>
    dsimp only
    exact ⟨rfl,by omega⟩
  | replicated weights counts replica base =>
    rw [show paid+extra+4=paid+4+extra by omega]
    exact project_extra_arithmetic _ _ _ _ _ _

private def weightedLayout (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryPortPreparation.prepareAndReduceClosedLayout D
  weightedWithRunner uniformRound T prep.1 prep.2 tape

private theorem weightedLayout_refines (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (weightedLayout uniformRound T D tape).1.map observeResult=(weightedClosed uniformRound T D tape).1.map observeResult ∧
      (weightedLayout uniformRound T D tape).2 ≤ (weightedClosed uniformRound T D tape).2+ClosedPortInputLayout.budget n := by
  let prep := BinaryPortPreparation.prepareAndReduceClosed D
  obtain ⟨fee,bounded,shape⟩ := BinaryPortPreparation.prepareAndReduceClosedLayout_refines D
  unfold weightedLayout weightedClosed
  dsimp only
  rw [shape]
  have joined := weighted_extra_arithmetic uniformRound T prep.1 prep.2 fee tape
  exact ⟨joined.1,joined.2.le.trans (Nat.add_le_add_left bounded _)⟩

private theorem weightedLayout_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Accounted (weightedLayout uniformRound T D tape) :=
  weighted_record_accounted uniformRound accounted T
    (BinaryPortPreparation.prepareAndReduceClosedLayout D).1
    (BinaryPortPreparation.prepareAndReduceClosedLayout D).2 tape

private def sizeLayout (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryHeavyPreparation.prepare D
  project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0 (weightedLayout uniformRound T prep.1.1.data tape)

private theorem sizeLayout_refines (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    (sizeLayout uniformRound T D tape).1.map observeResult=(sizeClosed uniformRound T D tape).1.map observeResult ∧
      (sizeLayout uniformRound T D tape).2 ≤ (sizeClosed uniformRound T D tape).2+ClosedPortInputLayout.budget n := by
  let p := BinaryHeavyPreparation.prepare D
  have size : p.1.1.size ≤ n :=
    (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
      (EncodedCubeRootThreshold.threshold n)
  have width := ClosedPortInputLayout.budget_mono size
  have compared := weightedLayout_refines uniformRound T p.1.1.data tape
  exact project_refines _ _ _ _ _ _ compared.1 (compared.2.trans (Nat.add_le_add_left width _))

def runnerUsingClosedLayout (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  let r := match mode with
    | .mass => weightedLayout uniform T D tape
    | .size => sizeLayout uniform T D tape
  (r.1.map charge,r.2)

theorem runnerUsingClosedLayout_refines (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let next := runnerUsingClosedLayout makeChain round mode T D tape
    let old := runnerUsingClosed makeChain round mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=old.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ old.2+ClosedPortInputLayout.budget n := by
  cases mode with
  | mass =>
    simp only [runnerUsingClosedLayout,runnerUsingClosed,Option.map_map]
    exact weightedLayout_refines (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape
  | size =>
    simp only [runnerUsingClosedLayout,runnerUsingClosed,Option.map_map]
    exact sizeLayout_refines (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape

theorem runnerUsingClosedLayout_accounted (makeChain : UniformChainBuilder) (budget : ℕ → ℕ)
    (sound : UniformChainBuilder.Sound makeChain) (metered : UniformChainBuilder.Paid makeChain budget)
    (round : Cutoff) (paid : Cutoff.Accounted round) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : PhysicalIntegerRounding.Result n}
    (reached : (runnerUsingClosedLayout makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingClosedLayout makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  have account {m : ℕ} (t : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform t P bits) :=
    uniformWithBuilder_accounted makeChain budget sound metered round paid t P bits
  cases mode with
  | mass =>
    simp only [runnerUsingClosedLayout] at reached ⊢
    exact charge_accounted (weightedLayout_accounted uniform account T D tape) reached
  | size =>
    simp only [runnerUsingClosedLayout,sizeLayout] at reached ⊢
    exact charge_accounted (project_accounted _ _ _ _ _ (weightedLayout_accounted uniform account _ _ _)) reached

open MeasuredVertexPullbacks (core core_value core_paid sample sample_value sample_paid)

private def weightedWithMeasuredPullbacks (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (r : Reduction n)
    (paid : ℕ) (tape : Bits) : Read (Result n) :=
  match r.reduced with
  | .zero mask _ =>
      let out := core r.prepared mask
      let work := r.work+out.1.2+5
      (some ⟨⟨out.1.1,tape,work⟩,paid+4⟩,work+paid+4+out.2)
  | .replicated _ counts replica _ =>
      projectWithWork (sample r.prepared counts replica) (r.work+5) (paid+4) 0
        (uniformRound T replica.input tape)

private theorem weightedWithMeasuredPullbacks_cost {n : ℕ} (uniformRound : UniformRunner) (T : ℕ)
    (r : Reduction n) (before priorFee newFee : ℕ) (tape : Bits) :
    let next := weightedWithMeasuredPullbacks uniformRound T (r.withPreparationWork before) newFee tape
    let prior := weightedWithMeasuredPullbacks uniformRound T r priorFee tape
    next.1.map observeResult=prior.1.map observeResult ∧
      next.2+r.prepared.work+priorFee=prior.2+before+newFee := by
  rcases r with ⟨⟨m,ports,D,oldWork⟩,reduced⟩
  let prepared : Prepared n := ⟨m,ports,D,oldWork⟩
  cases reduced with
  | zero mask base =>
    have same : core ({prepared with work := before} : Prepared n) mask=core prepared mask := rfl
    dsimp only [weightedWithMeasuredPullbacks,Reduction.withPreparationWork,Reduction.work]
    rw [same]
    exact ⟨rfl,by dsimp only [prepared]; omega⟩
  | replicated weights counts replica base =>
    have same : sample ({prepared with work := before} : Prepared n) counts replica=sample prepared counts replica := rfl
    dsimp only [weightedWithMeasuredPullbacks,Reduction.withPreparationWork,Reduction.work]
    rw [same]
    let component := (Input.Result.replicated weights counts replica base).work
    have after := projectWithWork_cost (sample prepared counts replica)
      (oldWork+component+4+5) (before+component+4+5) (priorFee+4) (newFee+4) 0
      (uniformRound T replica.input tape)
    refine ⟨after.1,?_⟩
    have eq := after.2
    change (projectWithWork (sample prepared counts replica)
      (before+component+4+5) (newFee+4) 0 (uniformRound T replica.input tape)).2+oldWork+priorFee =
      (projectWithWork (sample prepared counts replica)
      (oldWork+component+4+5) (priorFee+4) 0 (uniformRound T replica.input tape)).2+before+newFee
    omega

private theorem weightedWithMeasuredPullbacks_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ) (tape : Bits) :
    Accounted (weightedWithMeasuredPullbacks uniformRound T r paid tape) := by
  unfold weightedWithMeasuredPullbacks
  split
  · intro out reached
    obtain rfl := Option.some.inj reached
    dsimp only
    omega
  · exact projectWithWork_accounted _ _ _ _ _ (accounted T _ tape)

private def cloneCount {m : ℕ} : Input.Result m → ℕ
  | .zero _ _ => 0
  | .replicated _ counts _ _ => (cloneList counts).length

private theorem weightedWithMeasuredPullbacks_charge (uniformRound : UniformRunner) {n : ℕ} (T : ℕ)
    (r : Reduction n) (paid : ℕ) (tape : Bits) (ports : r.prepared.size ≤ 3*n)
    (clones : cloneCount r.reduced ≤ 4*n^2) :
    let old := weightedWithRunner uniformRound T r paid tape
    ∃ fee ≤ MeasuredVertexPullbacks.budget n,
      weightedWithMeasuredPullbacks uniformRound T r paid tape=(old.1,old.2+fee) := by
  dsimp only
  unfold weightedWithMeasuredPullbacks weightedWithRunner
  cases ran : r.reduced with
  | zero mask work =>
    refine ⟨(core r.prepared mask).2,
      (core_paid r.prepared mask).trans (MeasuredVertexPullbacks.coreBudget_le ports),?_⟩
    simp only [core_value]
  | replicated qs counts replica work =>
    rw [ran] at clones
    exact projectWithWork_charge _ _ _ _ _ _ _ (sample_value r.prepared counts replica)
      (fun mask => (sample_paid r.prepared counts replica mask).trans
        (MeasuredVertexPullbacks.sampleBudget_le ports clones))

private theorem layout_dimensions {n : ℕ} (D : Input n) :
    let prep := (BinaryPortPreparation.prepareAndReduceClosedLayout D).1
    prep.prepared.size ≤ 3*n ∧ cloneCount prep.reduced ≤ 4*n^2 := by
  obtain ⟨_,_,layout⟩ := BinaryPortPreparation.prepareAndReduceClosedLayout_refines D
  have closed := (BinaryPortPreparation.prepareAndReduceClosed_refines D).1
  dsimp only
  rw [layout,closed,BinaryPortPreparation.prepareAndReduce_value]
  refine ⟨EncodedUnitCostPreparation.build_size_le D,?_⟩
  let prepared := EncodedUnitCostPreparation.build D
  change cloneCount prepared.data.reduce ≤ _
  by_cases zero : prepared.data.totals.objective.num=0
  · rw [Input.reduce_zero _ zero]
    exact Nat.zero_le _
  · rw [Input.reduce_positive _ zero]
    have pos : 0<n := by
      by_contra none
      obtain rfl : n=0 := by omega
      exact zero (empty_objective_zero D)
    exact build_clone_count D pos zero

private def weightedLayoutPullbacks (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n)
    (tape : Bits) : Read (Result n) :=
  let prep := BinaryPortPreparation.prepareAndReduceClosedLayout D
  weightedWithMeasuredPullbacks uniformRound T prep.1 prep.2 tape

private theorem weightedLayoutPullbacks_charge (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n)
    (tape : Bits) : let old := weightedLayout uniformRound T D tape
    ∃ fee ≤ MeasuredVertexPullbacks.budget n, weightedLayoutPullbacks uniformRound T D tape=(old.1,old.2+fee) := by
  obtain ⟨ports,clones⟩ := layout_dimensions D
  exact weightedWithMeasuredPullbacks_charge uniformRound T _ _ tape ports clones

private def sizeLayoutPullbacks (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryHeavyPreparation.prepare D
  project (combinedMaskWithCost prep.1.1) (prep.1.2+5) (prep.2+4) 0 (weightedLayoutPullbacks uniformRound T prep.1.1.data tape)

private theorem sizeLayoutPullbacks_charge (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n)
    (tape : Bits) : let old := sizeLayout uniformRound T D tape
    ∃ fee ≤ MeasuredVertexPullbacks.budget n, sizeLayoutPullbacks uniformRound T D tape=(old.1,old.2+fee) := by
  let prep := BinaryHeavyPreparation.prepare D
  have size : prep.1.1.size ≤ n :=
    (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
      (EncodedCubeRootThreshold.threshold n)
  obtain ⟨fee,paid,same⟩ := weightedLayoutPullbacks_charge uniformRound T prep.1.1.data tape
  refine ⟨fee,paid.trans (MeasuredVertexPullbacks.budget_mono size),?_⟩
  unfold sizeLayoutPullbacks sizeLayout
  dsimp only
  rw [same,project_add_cost]

def runnerUsingClosedLayoutPullbacks (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  let result := match mode with
    | .mass => weightedLayoutPullbacks uniform T D tape
    | .size => sizeLayoutPullbacks uniform T D tape
  (result.1.map charge,result.2)

theorem runnerUsingClosedLayoutPullbacks_charge (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let old := runnerUsingClosedLayout makeChain round mode T D tape
    ∃ fee ≤ MeasuredVertexPullbacks.budget n,
      runnerUsingClosedLayoutPullbacks makeChain round mode T D tape=(old.1,old.2+fee) := by
  let uniform : UniformRunner := fun trials P bits => uniformUsingWithBuilder makeChain round trials P bits
  have run (new old : Read (Result n))
      (refines : ∃ fee ≤ MeasuredVertexPullbacks.budget n, new=(old.1,old.2+fee)) :
      ∃ fee ≤ MeasuredVertexPullbacks.budget n, (new.1.map charge,new.2)=(old.1.map charge,old.2+fee) := by
    obtain ⟨fee,paid,same⟩ := refines
    exact ⟨fee,paid,by rw [same]⟩
  cases mode
  · simp only [runnerUsingClosedLayoutPullbacks,runnerUsingClosedLayout]
    exact run (weightedLayoutPullbacks uniform T D tape) (weightedLayout uniform T D tape)
      (weightedLayoutPullbacks_charge uniform T D tape)
  · simp only [runnerUsingClosedLayoutPullbacks,runnerUsingClosedLayout]
    exact run (sizeLayoutPullbacks uniform T D tape) (sizeLayout uniform T D tape)
      (sizeLayoutPullbacks_charge uniform T D tape)

private def measuredUniform (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  uniformUsingMeasuredProjection makeChain round T D tape

private theorem weightedWithMeasuredPullbacks_builder_refines (makeChain reference : UniformChainBuilder)
    (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain) (priorSound : UniformChainBuilder.Sound reference)
    (metered : UniformChainBuilder.Paid makeChain budget) (mono : Monotone budget) (round : Cutoff)
    {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ) (tape : Bits) (clones : cloneCount r.reduced ≤ 4*n^2) :
    let next := weightedWithMeasuredPullbacks (measuredUniform makeChain round) T r paid tape
    let prior := weightedWithMeasuredPullbacks (measuredUniform reference round) T r paid tape
    next.1.map observeResult=prior.1.map observeResult ∧ next.2 ≤ prior.2+budget (6*(4*n^2)) := by
  dsimp only
  unfold weightedWithMeasuredPullbacks
  cases seen : r.reduced with
  | zero mask work => exact ⟨rfl,Nat.le_add_right _ _⟩
  | replicated weights counts replica work =>
    rw [seen] at clones
    obtain ⟨same,bounded⟩ := uniformUsingMeasuredProjection_builder_refines makeChain reference budget sound priorSound
      metered round T replica.input tape
    let next := measuredUniform makeChain round T replica.input tape
    let prior := measuredUniform reference round T replica.input tape
    have matched : next.1.map observeResult=prior.1.map observeResult := congrArg (Option.map observeResult) same
    have grown := mono (Nat.mul_le_mul_left 6 clones)
    exact projectWithWork_refines _ _ _ _ next prior matched (bounded.trans (Nat.add_le_add_left grown _))

private theorem weightedUniform_charge (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain)
    (round : Cutoff) {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ) (tape : Bits)
    (clones : cloneCount r.reduced ≤ 4*n^2) :
    let prior := weightedWithMeasuredPullbacks (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T r paid tape
    let next := weightedWithMeasuredPullbacks (measuredUniform makeChain round) T r paid tape
    ∃ fee ≤ MeasuredFinalPullbacks.uniformBudget (4*n^2), next=(prior.1,prior.2+fee) := by
  dsimp only
  unfold weightedWithMeasuredPullbacks
  cases found : r.reduced with
  | zero mask work => exact ⟨0,Nat.zero_le _,rfl⟩
  | replicated weights counts replica work =>
    rw [found] at clones
    obtain ⟨fee,work,same⟩ := uniformUsingMeasuredProjection_charge makeChain sound round T replica.input tape
    let projection := projectWithWork (sample r.prepared counts replica) (r.work+5) (paid+4) 0
    let current := measuredUniform makeChain round T replica.input tape
    let prior := uniformUsingWithBuilder makeChain round T replica.input tape
    refine ⟨fee,work.trans (MeasuredFinalPullbacks.uniformBudget_mono clones),?_⟩
    change projection current=((projection prior).1,(projection prior).2+fee)
    have value : current=(prior.1,prior.2+fee) := same
    rw [value]
    exact projectWithWork_add_cost _ _ _ _ _ _

private theorem weightedLayoutUniform_charge (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain)
    (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := weightedLayoutPullbacks (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape
    let next := weightedLayoutPullbacks (measuredUniform makeChain round) T D tape
    ∃ fee ≤ MeasuredFinalPullbacks.uniformBudget (4*n^2), next=(prior.1,prior.2+fee) := by
  let prep := BinaryPortPreparation.prepareAndReduceClosedLayout D
  exact weightedUniform_charge makeChain sound round T prep.1 prep.2 tape (layout_dimensions D).2

private def sizeLayoutFinal (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    Read (Result n) :=
  let prep := BinaryHeavyPreparation.prepare D
  projectWithWork (MeasuredFinalPullbacks.heavy prep.1.1) (prep.1.2+5) (prep.2+4) 0
    (weightedLayoutPullbacks uniformRound T prep.1.1.data tape)

private theorem sizeLayoutFinal_charge (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain)
    (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := sizeLayoutPullbacks (fun t P bits => uniformUsingWithBuilder makeChain round t P bits) T D tape
    let next := sizeLayoutFinal (measuredUniform makeChain round) T D tape
    ∃ fee ≤ MeasuredFinalPullbacks.budget n, next=(prior.1,prior.2+fee) := by
  let prep := BinaryHeavyPreparation.prepare D
  let residual := prep.1.1
  have size : residual.size ≤ n := by
    change (BinaryHeavyPreparation.prepare D).1.1.size ≤ n
    exact (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
      (EncodedCubeRootThreshold.threshold n)
  let before := weightedLayoutPullbacks (fun t P bits => uniformUsingWithBuilder makeChain round t P bits)
    T residual.data tape
  let after := weightedLayoutPullbacks (measuredUniform makeChain round) T residual.data tape
  let projectOld := project (combinedMaskWithCost residual) (prep.1.2+5) (prep.2+4) 0
  let projectNew := projectWithWork (MeasuredFinalPullbacks.heavy residual) (prep.1.2+5) (prep.2+4) 0
  obtain ⟨inner,innerCost,weighted⟩ := weightedLayoutUniform_charge makeChain sound round T residual.data tape
  obtain ⟨outer,outerCost,pulled⟩ := projectWithWork_charge (combinedMaskWithCost residual)
    (MeasuredFinalPullbacks.heavy residual) (prep.1.2+5) (prep.2+4) 0
    (MeasuredFinalPullbacks.heavyBudget n n) after (MeasuredFinalPullbacks.heavy_value residual)
    (fun mask => (MeasuredFinalPullbacks.heavy_paid residual mask).trans
      (MeasuredFinalPullbacks.heavyBudget_mono le_rfl size))
  have sub : 4*residual.size^2 ≤ 4*n^2 := by gcongr
  refine ⟨inner+outer,Nat.add_le_add (innerCost.trans (MeasuredFinalPullbacks.uniformBudget_mono sub)) outerCost,?_⟩
  change projectNew after=((projectOld before).1,(projectOld before).2+(inner+outer))
  have exactInner : after=(before.1,before.2+inner) := weighted
  have exactOuter : projectNew after=((projectOld after).1,(projectOld after).2+outer) := pulled
  have oldCharge : projectOld (before.1,before.2+inner)=((projectOld before).1,(projectOld before).2+inner) :=
    project_add_cost _ _ _ _ _ _
  rw [exactOuter,exactInner,oldCharge]
  simp only [Nat.add_assoc]

def runnerUsingClosedLayoutFinal (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  let result := match mode with
    | .mass => weightedLayoutPullbacks uniform T D tape
    | .size => sizeLayoutFinal uniform T D tape
  (result.1.map charge,result.2)

theorem runnerUsingClosedLayoutFinal_charge (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain)
    (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let old := runnerUsingClosedLayoutPullbacks makeChain round mode T D tape
    ∃ fee ≤ MeasuredFinalPullbacks.budget n,
      runnerUsingClosedLayoutFinal makeChain round mode T D tape=(old.1,old.2+fee) := by
  let old : UniformRunner := fun t P bits => uniformUsingWithBuilder makeChain round t P bits
  let new : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  have run (next prior : Read (Result n))
      (refines : ∃ fee ≤ MeasuredFinalPullbacks.budget n, next=(prior.1,prior.2+fee)) :
      ∃ fee ≤ MeasuredFinalPullbacks.budget n, (next.1.map charge,next.2)=(prior.1.map charge,prior.2+fee) := by
    obtain ⟨fee,paid,same⟩ := refines
    exact ⟨fee,paid,by rw [same]⟩
  cases mode
  · simp only [runnerUsingClosedLayoutFinal,runnerUsingClosedLayoutPullbacks]
    apply run (weightedLayoutPullbacks new T D tape) (weightedLayoutPullbacks old T D tape)
    obtain ⟨fee,paid,same⟩ := weightedLayoutUniform_charge makeChain sound round T D tape
    exact ⟨fee,paid.trans (Nat.le_add_right _ _),same⟩
  · simp only [runnerUsingClosedLayoutFinal,runnerUsingClosedLayoutPullbacks]
    exact run (sizeLayoutFinal new T D tape) (sizeLayoutPullbacks old T D tape)
      (sizeLayoutFinal_charge makeChain sound round T D tape)

/-- A weighted preparation supplies its reference reduction and arithmetic fee
with a separate charge for additional measured work. -/
abbrev MeasuredPreparation := ∀ {m : ℕ}, Input m → (Reduction m × ℕ) × ℕ

/-- A replacement can change the preparation counter and add measured work
while keeping the reduction data and the arithmetic fee. -/
def PreparationWorkRefines (prepare reference : MeasuredPreparation) (bound : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (D : Input n), ∃ work extra,
    prepare D=(((reference D).1.1.withPreparationWork work,(reference D).1.2),(reference D).2+extra) ∧
      work+extra ≤ (reference D).1.1.prepared.work+bound n

/-- The reduction remains identical apart from its preparation work. The
preparation, arithmetic and additional charges may vary within a bound. -/
def PreparationAccountingRefines (prepare reference : MeasuredPreparation) (bound : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (D : Input n), ∃ work arithmetic extra,
    prepare D=(((reference D).1.1.withPreparationWork work,arithmetic),(reference D).2+extra) ∧
      work+arithmetic+extra ≤ (reference D).1.1.prepared.work+(reference D).1.2+bound n

theorem PreparationWorkRefines.accounting {prepare reference : MeasuredPreparation} {bound : ℕ → ℕ}
    (correct : PreparationWorkRefines prepare reference bound) : PreparationAccountingRefines prepare reference bound := by
  intro n D
  obtain ⟨work,extra,same,paid⟩ := correct D
  refine ⟨work,(reference D).1.2,extra,same,?_⟩
  change work+extra ≤ (reference D).1.1.prepared.work+bound n at paid
  change work+(reference D).1.2+extra ≤ (reference D).1.1.prepared.work+(reference D).1.2+bound n
  omega

/-- A size preparation supplies its reference heavy residual and two fees,
along with the additional measured charge. -/
abbrev MeasuredResidual := ∀ {m : ℕ}, Input m → ((EncodedHeavyVertexPreparation.Residual m × ℕ) × ℕ) × ℕ

def retainedHeavyPreparation : MeasuredResidual :=
  fun D => (BinaryHeavyPreparation.prepare D,0)

def closedLayoutPreparation : MeasuredPreparation :=
  fun D => (BinaryPortPreparation.prepareAndReduceClosedLayout D,0)

private def weightedWithPreparation (prepare : MeasuredPreparation) (uniform : UniformRunner) {n : ℕ}
    (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let prepared := prepare D
  let inner := weightedWithMeasuredPullbacks uniform T prepared.1.1 prepared.1.2 tape
  (inner.1,inner.2+prepared.2)

private theorem weightedWithPreparation_charge (prepare reference : MeasuredPreparation)
    (uniform : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) (fee : ℕ)
    (same : prepare D=((reference D).1,(reference D).2+fee)) :
    let prior := weightedWithPreparation reference uniform T D tape
    weightedWithPreparation prepare uniform T D tape=(prior.1,prior.2+fee) := by
  simp only [weightedWithPreparation,same,Nat.add_assoc]

private theorem weightedWithPreparation_refines (prepare reference : MeasuredPreparation) (bound : ℕ → ℕ)
    (correct : PreparationAccountingRefines prepare reference bound)
    (uniform : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let next := weightedWithPreparation prepare uniform T D tape
    let prior := weightedWithPreparation reference uniform T D tape
    next.1.map observeResult=prior.1.map observeResult ∧ next.2 ≤ prior.2+bound n := by
  obtain ⟨work,arithmetic,extra,same,paid⟩ := correct D
  change work+arithmetic+extra ≤ (reference D).1.1.prepared.work+(reference D).1.2+bound n at paid
  have compared := weightedWithMeasuredPullbacks_cost uniform T (reference D).1.1 work (reference D).1.2 arithmetic tape
  simp only [weightedWithPreparation,same]
  dsimp only at compared ⊢
  exact ⟨compared.1,by have changed := compared.2; omega⟩

private def sizeWithPreparation (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (uniform : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let ready := residual D
  let prepared := ready.1
  let inner := weightedWithPreparation prepare uniform T prepared.1.1.data tape
  let result := projectWithWork (MeasuredFinalPullbacks.heavy prepared.1.1)
    (prepared.1.2+5) (prepared.2+4) 0 inner
  (result.1,result.2+ready.2)

def runnerUsingMeasuredPreparation (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  let result := match mode with
    | .mass => weightedWithPreparation prepare uniform T D tape
    | .size => sizeWithPreparation prepare residual uniform T D tape
  (result.1.map charge,result.2)

theorem runnerUsingMeasuredPreparation_closedLayout (makeChain : UniformChainBuilder) (round : Cutoff)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    runnerUsingMeasuredPreparation closedLayoutPreparation retainedHeavyPreparation makeChain round mode T D tape=
      runnerUsingClosedLayoutFinal makeChain round mode T D tape := by
  cases mode <;> simp only [runnerUsingMeasuredPreparation,runnerUsingClosedLayoutFinal,
    sizeWithPreparation,retainedHeavyPreparation,weightedWithPreparation,closedLayoutPreparation,
    sizeLayoutFinal,weightedLayoutPullbacks,Nat.add_zero]

theorem runnerUsingMeasuredPreparation_builder_refines (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    {prepCap : ℕ → ℕ} (prepared : PreparationAccountingRefines prepare closedLayoutPreparation prepCap)
    (makeChain reference : UniformChainBuilder) (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain)
    (priorSound : UniformChainBuilder.Sound reference) (metered : UniformChainBuilder.Paid makeChain budget)
    (mono : Monotone budget) (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode)
    (T : ℕ) (D : Input n) (tape : Bits) (heavySize : (residual D).1.1.1.size ≤ n) :
    let next := runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape
    let prior := runnerUsingMeasuredPreparation prepare residual reference round mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=prior.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ prior.2+budget (6*(4*n^2)) := by
  let nextUniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  let priorUniform : UniformRunner := fun t P bits => measuredUniform reference round t P bits
  have clones {m : ℕ} (P : Input m) : cloneCount (prepare P).1.1.reduced ≤ 4*m^2 := by
    obtain ⟨work,arithmetic,extra,exactPrep,_⟩ := prepared P
    change prepare P=(((closedLayoutPreparation P).1.1.withPreparationWork work,arithmetic),
      (closedLayoutPreparation P).2+extra) at exactPrep
    rw [exactPrep]
    exact (layout_dimensions P).2
  have weighted {m : ℕ} (P : Input m) :
      let next := weightedWithPreparation prepare nextUniform T P tape
      let prior := weightedWithPreparation prepare priorUniform T P tape
      next.1.map observeResult=prior.1.map observeResult ∧ next.2 ≤ prior.2+budget (6*(4*m^2)) := by
    obtain ⟨same,paid⟩ := weightedWithMeasuredPullbacks_builder_refines makeChain reference budget sound priorSound
      metered mono round T (prepare P).1.1 (prepare P).1.2 tape (clones P)
    simp only [weightedWithPreparation]
    exact ⟨same,(Nat.add_le_add_right paid _).trans_eq (Nat.add_right_comm _ _ _)⟩
  have observed (r : Read (Result n)) :
      (r.1.map charge).map PhysicalIntegerRounding.Result.observe=r.1.map observeResult := by
    rw [Option.map_map]
    rfl
  cases mode
  · simpa only [runnerUsingMeasuredPreparation,observed] using weighted D
  · let ready := residual D
    let next := weightedWithPreparation prepare nextUniform T ready.1.1.1.data tape
    let prior := weightedWithPreparation prepare priorUniform T ready.1.1.1.data tape
    obtain ⟨same,paid⟩ := weighted ready.1.1.1.data
    have growth : 6*(4*ready.1.1.1.size^2) ≤ 6*(4*n^2) := by gcongr
    have fee : next.2 ≤ prior.2+budget (6*(4*n^2)) :=
      paid.trans (Nat.add_le_add_left (mono growth) _)
    obtain ⟨sameResult,paidResult⟩ := projectWithWork_refines (MeasuredFinalPullbacks.heavy ready.1.1.1)
      (ready.1.1.2+5) (ready.1.2+4) 0 next prior same fee
    simp only [runnerUsingMeasuredPreparation,observed,sizeWithPreparation]
    exact ⟨sameResult,(Nat.add_le_add_right paidResult _).trans_eq (Nat.add_right_comm _ _ _)⟩

theorem runnerUsingMeasuredPreparation_refines_accounting (prepare reference : MeasuredPreparation) (residual : MeasuredResidual)
    (innerBound : ℕ → ℕ) (innerMono : Monotone innerBound)
    (weighted : PreparationAccountingRefines prepare reference innerBound)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) (outerBound : ℕ)
    (heavy : ∃ fee ≤ outerBound, residual D=(BinaryHeavyPreparation.prepare D,fee)) :
    let prior := runnerUsingMeasuredPreparation reference retainedHeavyPreparation makeChain round mode T D tape
    let next := runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=prior.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ prior.2+(innerBound n+outerBound) := by
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  have observed (r : Read (Result n)) :
      (r.1.map charge).map PhysicalIntegerRounding.Result.observe=r.1.map observeResult := by
    rw [Option.map_map]
    rfl
  cases mode
  · simp only [runnerUsingMeasuredPreparation,observed]
    obtain ⟨same,paid⟩ := weightedWithPreparation_refines prepare reference innerBound weighted uniform T D tape
    exact ⟨same,paid.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  · let ready := BinaryHeavyPreparation.prepare D
    have size : ready.1.1.size ≤ n :=
      (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
        (EncodedCubeRootThreshold.threshold n)
    obtain ⟨fee,paid,reached⟩ := heavy
    let new := weightedWithPreparation prepare uniform T ready.1.1.data tape
    let old := weightedWithPreparation reference uniform T ready.1.1.data tape
    obtain ⟨same,work⟩ := weightedWithPreparation_refines prepare reference innerBound weighted uniform T ready.1.1.data tape
    have narrowed : new.2 ≤ old.2+innerBound n :=
      work.trans (Nat.add_le_add_left (innerMono size) _)
    obtain ⟨matched,bounded⟩ := projectWithWork_refines (MeasuredFinalPullbacks.heavy ready.1.1)
      (ready.1.2+5) (ready.2+4) 0 new old same narrowed
    simp only [runnerUsingMeasuredPreparation,observed]
    unfold sizeWithPreparation
    dsimp only
    rw [reached]
    dsimp only [retainedHeavyPreparation,Nat.add_zero]
    exact ⟨matched,(Nat.add_le_add bounded paid).trans (by rw [Nat.add_assoc])⟩

theorem runnerUsingMeasuredPreparation_refines (prepare reference : MeasuredPreparation) (residual : MeasuredResidual)
    (innerBound : ℕ → ℕ) (innerMono : Monotone innerBound)
    (weighted : PreparationWorkRefines prepare reference innerBound)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) (outerBound : ℕ)
    (heavy : ∃ fee ≤ outerBound, residual D=(BinaryHeavyPreparation.prepare D,fee)) :
    let prior := runnerUsingMeasuredPreparation reference retainedHeavyPreparation makeChain round mode T D tape
    let next := runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=prior.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ prior.2+(innerBound n+outerBound) :=
  runnerUsingMeasuredPreparation_refines_accounting prepare reference residual innerBound innerMono weighted.accounting
    makeChain round mode T D tape outerBound heavy

theorem runnerUsingMeasuredPreparation_result_paid (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain)
    (metered : UniformChainBuilder.Paid makeChain budget) (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    (out : PhysicalIntegerRounding.Result n)
    (reached : (runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  have inner {m : ℕ} (T : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform T P bits) := by
    obtain ⟨fee,_,same⟩ := uniformUsingMeasuredProjection_charge makeChain sound round T P bits
    change Accounted (uniformUsingMeasuredProjection makeChain round T P bits)
    rw [same]
    intro out reached
    exact (uniformWithBuilder_accounted makeChain budget sound metered round paid T P bits out reached).trans
      (Nat.le_add_right _ fee)
  have charged {m : ℕ} (r : Read (Result m)) (fee : ℕ) (work : Accounted r) :
      Accounted (r.1,r.2+fee) := fun result ran => (work result ran).trans (Nat.le_add_right _ fee)
  have weighted {m : ℕ} (T : ℕ) (P : Input m) (bits : Bits) :
      Accounted (weightedWithPreparation prepare uniform T P bits) :=
    charged _ _ (weightedWithMeasuredPullbacks_accounted uniform inner T _ _ bits)
  cases mode
  · exact charge_accounted (weighted T D tape) reached
  · let ready := residual D
    have size : Accounted (sizeWithPreparation prepare residual uniform T D tape) :=
      charged _ ready.2 (projectWithWork_accounted _ _ _ _ _
        (weighted T ready.1.1.1.data tape))
    exact charge_accounted size reached

theorem runnerUsingMeasuredPreparation_charge_of_work (prepare reference : MeasuredPreparation) (residual : MeasuredResidual)
    (innerBound : ℕ → ℕ) (innerMono : Monotone innerBound)
    (weighted : ∀ {m : ℕ} (D : Input m), ∃ fee ≤ innerBound m, prepare D=((reference D).1,(reference D).2+fee))
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) (outerBound : ℕ)
    (heavy : ∃ fee ≤ outerBound, residual D=(BinaryHeavyPreparation.prepare D,fee)) :
    let prior := runnerUsingMeasuredPreparation reference retainedHeavyPreparation makeChain round mode T D tape
    ∃ fee ≤ innerBound n+outerBound,
      runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape=(prior.1,prior.2+fee) := by
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  cases mode
  · obtain ⟨fee,bounded,same⟩ := weighted D
    refine ⟨fee,bounded.trans (Nat.le_add_right _ _),?_⟩
    have compared := weightedWithPreparation_charge prepare reference uniform T D tape fee same
    simp only [runnerUsingMeasuredPreparation]
    change ((weightedWithPreparation prepare uniform T D tape).1.map charge,
      (weightedWithPreparation prepare uniform T D tape).2)=_
    rw [compared]
  · let ready := BinaryHeavyPreparation.prepare D
    have size : ready.1.1.size ≤ n :=
      (BinaryHeavyPreparation.prepare_value D).symm ▸ EncodedHeavyVertexPreparation.build_size_le D
        (EncodedCubeRootThreshold.threshold n)
    obtain ⟨inner,paid,same⟩ := weighted ready.1.1.data
    obtain ⟨outer,bounded,reached⟩ := heavy
    refine ⟨inner+outer,Nat.add_le_add (paid.trans (innerMono size)) bounded,?_⟩
    have compared := weightedWithPreparation_charge prepare reference uniform T ready.1.1.data tape inner same
    change ((sizeWithPreparation prepare residual uniform T D tape).1.map charge,
      (sizeWithPreparation prepare residual uniform T D tape).2)=_
    have whole : sizeWithPreparation prepare residual uniform T D tape =
        ((sizeWithPreparation reference retainedHeavyPreparation uniform T D tape).1,
          (sizeWithPreparation reference retainedHeavyPreparation uniform T D tape).2+(inner+outer)) := by
      dsimp only [sizeWithPreparation]
      rw [reached]
      dsimp only [retainedHeavyPreparation]
      rw [compared,projectWithWork_add_cost]
      simp only [Nat.add_zero,Nat.add_assoc]
      rfl
    rw [whole]
    rfl

theorem runnerUsingMeasuredPreparation_charge (prepare reference : MeasuredPreparation) (residual : MeasuredResidual)
    (innerBound outerBound : ℕ → ℕ) (innerMono : Monotone innerBound)
    (weighted : ∀ {m : ℕ} (D : Input m), ∃ fee ≤ innerBound m, prepare D=((reference D).1,(reference D).2+fee))
    (heavy : ∀ {m : ℕ} (D : Input m), ∃ fee ≤ outerBound m, residual D=(BinaryHeavyPreparation.prepare D,fee))
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := runnerUsingMeasuredPreparation reference retainedHeavyPreparation makeChain round mode T D tape
    ∃ fee ≤ innerBound n+outerBound n,
      runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape=(prior.1,prior.2+fee) :=
  runnerUsingMeasuredPreparation_charge_of_work prepare reference residual innerBound innerMono weighted
    makeChain round mode T D tape (outerBound n) (heavy D)

def runnerUsingSurvivorPreparation (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalIntegerRounding.Result n) :=
  runnerUsingMeasuredPreparation BinaryPortPreparation.prepareAndReduceMeasuredSurvivors
    retainedHeavyPreparation makeChain round mode T D tape

theorem runnerUsingSurvivorPreparation_charge (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := runnerUsingClosedLayoutFinal makeChain round mode T D tape
    ∃ extra ≤ MeasuredSurvivorPreparation.budget n,
      runnerUsingSurvivorPreparation makeChain round mode T D tape=(prior.1,prior.2+extra) := by
  have prep {m : ℕ} (P : Input m) : ∃ fee ≤ MeasuredSurvivorPreparation.budget m,
      BinaryPortPreparation.prepareAndReduceMeasuredSurvivors P=
        ((closedLayoutPreparation P).1,(closedLayoutPreparation P).2+fee) := by
    simpa only [closedLayoutPreparation,Nat.zero_add] using BinaryPortPreparation.prepareAndReduceMeasuredSurvivors_charge P
  simpa only [runnerUsingSurvivorPreparation,runnerUsingMeasuredPreparation_closedLayout,Nat.add_zero] using
    runnerUsingMeasuredPreparation_charge
    BinaryPortPreparation.prepareAndReduceMeasuredSurvivors closedLayoutPreparation retainedHeavyPreparation
    (fun m => MeasuredSurvivorPreparation.budget m) (fun _ => 0)
    (fun _ _ => MeasuredSurvivorPreparation.budget_mono) prep (fun _ => ⟨0,le_rfl,rfl⟩)
    makeChain round mode T D tape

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

open EncodedUnitCostPreparation
open MeasuredVertexPullbacks (core core_value sample sample_value)

private def weightedWithAddressedPullbacks (uniformRound : UniformRunner) {n : ℕ} (T : ℕ) (r : Reduction n)
    (paid : ℕ) (tape : Bits) : Read (Result n) :=
  match r.reduced with
  | .zero mask _ =>
      let out := AddressedProjectionPullbacks.core r.prepared.ports id mask
      let work := r.work+out.1.2+5
      (some ⟨⟨out.1.1,tape,work⟩,paid+4⟩,work+paid+4+out.2)
  | .replicated _ counts replica _ =>
      projectWithWork (AddressedProjectionPullbacks.sample r.prepared counts replica) (r.work+5) (paid+4) 0
        (uniformRound T replica.input tape)

private theorem projectWithWork_change_decoder {n m : ℕ} (next prior : Flags m → (Flags n × ℕ) × ℕ)
    (work first last cap : ℕ) (input : Read (Result m))
    (equal : ∀ mask, (next mask).1=(prior mask).1) (room : ∀ mask, (next mask).2 ≤ cap) :
    (projectWithWork next work first last input).1=(projectWithWork prior work first last input).1 ∧
      (projectWithWork next work first last input).2 ≤ (projectWithWork prior work first last input).2+cap := by
  cases seen : input.1 with
  | none => simp only [projectWithWork,seen,true_and]; omega
  | some result =>
    have fee := room result.cut.mask
    simp only [projectWithWork,seen,equal,true_and]
    omega

private theorem weightedWithAddressedPullbacks_refines {n : ℕ} (uniformRound : UniformRunner) (T : ℕ)
    (r : Reduction n) (paid : ℕ) (tape : Bits) (ports : r.prepared.size ≤ 3*n)
    (clones : cloneCount r.reduced ≤ 4*n^2) :
    let next := weightedWithAddressedPullbacks uniformRound T r paid tape
    let prior := weightedWithMeasuredPullbacks uniformRound T r paid tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedProjectionPullbacks.weightedBudget n := by
  unfold weightedWithAddressedPullbacks weightedWithMeasuredPullbacks
  dsimp only
  cases seen : r.reduced with
  | zero mask _ =>
    have b := (AddressedProjectionPullbacks.core_paid r.prepared.ports id mask).trans
      (AddressedProjectionPullbacks.budget_mono (m := n) le_rfl ports)
    have equal : (AddressedProjectionPullbacks.core r.prepared.ports id mask).1=(core r.prepared mask).1 :=
      (AddressedProjectionPullbacks.prepared_core_value r.prepared mask).trans (core_value r.prepared mask).symm
    simp only [equal,AddressedProjectionPullbacks.weightedBudget,true_and]
    omega
  | replicated _ counts replica _ =>
    have count : (cloneList counts).length ≤ 4*n^2 := by simpa only [seen,cloneCount] using clones
    apply projectWithWork_change_decoder
    · intro mask
      exact (AddressedProjectionPullbacks.sample_value r.prepared counts replica mask).trans
        (sample_value r.prepared counts replica mask).symm
    · intro mask
      exact ((AddressedProjectionPullbacks.sample_paid r.prepared counts replica mask).trans
        (AddressedProjectionPullbacks.sampleBudget_mono le_rfl ports count)).trans (Nat.le_add_left _ _)

private theorem weightedWithAddressedPullbacks_accounted (uniformRound : UniformRunner)
    (accounted : ∀ {m : ℕ} (T : ℕ) (D : Input m) (tape : Bits), Accounted (uniformRound T D tape))
    {n : ℕ} (T : ℕ) (r : Reduction n) (paid : ℕ) (tape : Bits) :
    Accounted (weightedWithAddressedPullbacks uniformRound T r paid tape) := by
  unfold weightedWithAddressedPullbacks
  split
  · intro out reached
    obtain rfl := Option.some.inj reached
    dsimp only
    omega
  · exact projectWithWork_accounted _ _ _ _ _ (accounted T _ tape)

def PreparationDimensions (prepare : MeasuredPreparation) : Prop :=
  ∀ {n : ℕ} (D : Input n),
    (prepare D).1.1.prepared.size ≤ 3*n ∧ cloneCount (prepare D).1.1.reduced ≤ 4*n^2

theorem preparationDimensions_of_accounting {prepare : MeasuredPreparation} {bound : ℕ → ℕ}
    (accounts : PreparationAccountingRefines prepare closedLayoutPreparation bound) :
    PreparationDimensions prepare := by
  intro n D
  obtain ⟨work,arithmetic,extra,same,_⟩ := accounts D
  rw [same]
  exact layout_dimensions D

private def addressedWeightedPreparation (prepare : MeasuredPreparation) (uniform : UniformRunner)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let formed := prepare D
  let inner := weightedWithAddressedPullbacks uniform T formed.1.1 formed.1.2 tape
  (inner.1,inner.2+formed.2)

private theorem addressedWeightedPreparation_refines (prepare : MeasuredPreparation)
    (fits : PreparationDimensions prepare) (uniform : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n)
    (tape : Bits) :
    let next := addressedWeightedPreparation prepare uniform T D tape
    let prior := weightedWithPreparation prepare uniform T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedProjectionPullbacks.weightedBudget n := by
  have ⟨ports,clones⟩ := fits D
  have checked := weightedWithAddressedPullbacks_refines uniform T (prepare D).1.1 (prepare D).1.2 tape ports clones
  refine ⟨checked.1,?_⟩
  have fee := checked.2
  dsimp only [addressedWeightedPreparation,weightedWithPreparation] at *
  omega

private def addressedSizePreparation (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (uniform : UniformRunner) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  let ready := residual D
  let prepared := ready.1
  let inner := addressedWeightedPreparation prepare uniform T prepared.1.1.data tape
  let result := projectWithWork (MeasuredFinalPullbacks.heavy prepared.1.1) (prepared.1.2+5) (prepared.2+4) 0 inner
  (result.1,result.2+ready.2)

def runnerUsingAddressedWeightedPullbacks (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  let out := match mode with
    | .mass => addressedWeightedPreparation prepare uniform T D tape
    | .size => addressedSizePreparation prepare residual uniform T D tape
  (out.1.map charge,out.2)

theorem runnerUsingAddressedWeightedPullbacks_refines (prepare : MeasuredPreparation) (fits : PreparationDimensions prepare)
    (residual : MeasuredResidual)
    (sizeCap : ∀ {m : ℕ} (D : Input m), (residual D).1.1.1.size ≤ m)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let next := runnerUsingAddressedWeightedPullbacks prepare residual makeChain round mode T D tape
    let prior := runnerUsingMeasuredPreparation prepare residual makeChain round mode T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedProjectionPullbacks.weightedBudget n := by
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  cases mode with
  | mass =>
    have checked := addressedWeightedPreparation_refines prepare fits uniform T D tape
    exact ⟨congrArg (Option.map charge) checked.1,checked.2⟩
  | size =>
    let p := (residual D).1
    let next := addressedWeightedPreparation prepare uniform T p.1.1.data tape
    let prior := weightedWithPreparation prepare uniform T p.1.1.data tape
    have checked := addressedWeightedPreparation_refines prepare fits uniform T p.1.1.data tape
    have same : next.1=prior.1 := checked.1
    have cost : next.2 ≤ prior.2+AddressedProjectionPullbacks.weightedBudget n :=
      checked.2.trans (Nat.add_le_add_left (AddressedProjectionPullbacks.weightedBudget_mono (sizeCap D)) _)
    let finish := projectWithWork (MeasuredFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0
    have result : (finish next).1=(finish prior).1 := by
      unfold finish projectWithWork
      rw [same]
      cases prior.1 <;> rfl
    have work := (projectWithWork_refines (MeasuredFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0 next prior
      (congrArg (Option.map observeResult) same) cost).2
    exact ⟨congrArg (Option.map charge) result,by
      change (finish next).2+(residual D).2 ≤ (finish prior).2+(residual D).2+_
      change (finish next).2 ≤ (finish prior).2+_ at work
      omega⟩

theorem runnerUsingAddressedWeightedPullbacks_result_paid (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain)
    (metered : UniformChainBuilder.Paid makeChain budget) (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    (out : PhysicalIntegerRounding.Result n)
    (reached : (runnerUsingAddressedWeightedPullbacks prepare residual makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingAddressedWeightedPullbacks prepare residual makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun t P bits => measuredUniform makeChain round t P bits
  have inner {m : ℕ} (t : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform t P bits) := by
    obtain ⟨fee,_,same⟩ := uniformUsingMeasuredProjection_charge makeChain sound round t P bits
    change Accounted (uniformUsingMeasuredProjection makeChain round t P bits)
    rw [same]
    intro out reached
    exact (uniformWithBuilder_accounted makeChain budget sound metered round paid t P bits out reached).trans
      (Nat.le_add_right _ fee)
  have charged {m : ℕ} (r : Read (Result m)) (fee : ℕ) (work : Accounted r) :
      Accounted (r.1,r.2+fee) := fun result ran => (work result ran).trans (Nat.le_add_right _ fee)
  have weighted {m : ℕ} (T : ℕ) (P : Input m) (bits : Bits) :
      Accounted (addressedWeightedPreparation prepare uniform T P bits) :=
    charged _ _ (weightedWithAddressedPullbacks_accounted uniform inner T _ _ bits)
  cases mode
  · exact charge_accounted (weighted T D tape) reached
  · let ready := residual D
    have size : Accounted (addressedSizePreparation prepare residual uniform T D tape) :=
      charged _ ready.2 (projectWithWork_accounted _ _ _ _ _ (weighted T ready.1.1.1.data tape))
    exact charge_accounted size reached

open EncodedUniformChain EncodedUniformOutput EncodedUniformWeightParameters

private def uniformProjectAddressed {n : ℕ} (p : Parameters n) (setup : ℕ) (chain : Chain p.counts)
    (round : Cutoff) (T : ℕ) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let cut := round T chain.data.adjacency chain.cutoff tape
  projectWithWork (AddressedFinalPullbacks.chain chain) (p.work+chain.work+10) setup 6
    (cut.1.map (fun (r,q) => ⟨r,q⟩),cut.2)

private def uniformUsingAddressedFinalProjection (makeChain : UniformChainBuilder) (round : Cutoff)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let test := BinaryRawRational.le Code.one p.total
  if test.1 then
    let level := BinaryUniformArithmetic.cutoff p.average
    let prepared := makeChain p.ports p.average p.counts level.1
    let result := uniformProjectAddressed p (ready.2+test.2+level.2) prepared.1 round T tape
    (result.1,result.2+prepared.2)
  else
    let work := p.work+4*n+10
    let paid := ready.2+test.2+6
    (some ⟨⟨Vector.replicate n false,tape,work⟩,paid⟩,work+paid)

private theorem uniformUsingAddressedFinalProjection_charge (makeChain : UniformChainBuilder)
    (sound : UniformChainBuilder.Sound makeChain) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := uniformUsingWithBuilder makeChain round T D tape
    ∃ extra ≤ AddressedFinalPullbacks.uniformBudget n,
      uniformUsingAddressedFinalProjection makeChain round T D tape=(prior.1,prior.2+extra) := by
  let ready := BinaryUniformArithmetic.compute D
  let p := ready.1
  let test := BinaryRawRational.le Code.one p.total
  let level := BinaryUniformArithmetic.cutoff p.average
  unfold uniformUsingWithBuilder uniformUsingAddressedFinalProjection
  dsimp only
  split
  next pass =>
    have positive : nontrivial D=true := by
      change test.1=true at pass
      unfold test p ready at pass
      rw [BinaryRawRational.le_value,BinaryUniformArithmetic.compute_value] at pass
      exact pass
    have mass : 0<(compute D).total.realValue := by
      rw [compute_total]
      exact lt_of_lt_of_le (by norm_num) ((nontrivial_iff D).mp positive)
    let done := makeChain p.ports p.average p.counts level.1
    have size : done.1.size ≤ 6*n := by
      change (makeChain p.ports p.average p.counts level.1).1.size ≤ 6*n
      rw [sound]
      dsimp only [p,ready,level]
      rw [BinaryUniformArithmetic.compute_value,BinaryUniformArithmetic.cutoff_value]
      exact expand_size_bound D mass
    let setup := ready.2+test.2+level.2
    let prior := uniformProject p setup done.1 round T tape
    let next := uniformProjectAddressed p setup done.1 round T tape
    obtain ⟨extra,paid,same⟩ := projectWithWork_charge _ _ _ _ _
      (AddressedFinalPullbacks.uniformBudget n) _ (AddressedFinalPullbacks.chain_value done.1)
      (fun mask => (AddressedFinalPullbacks.chain_paid done.1 mask).trans
        (AddressedFinalPullbacks.chainBudget_mono le_rfl size))
    refine ⟨extra,paid,?_⟩
    change (next.1,next.2+done.2)=(prior.1,prior.2+done.2+extra)
    change next=(prior.1,prior.2+extra) at same
    rw [same]
    simp only [Nat.add_right_comm]
  next => exact ⟨0,Nat.zero_le _,rfl⟩

private def addressedUniform (makeChain : UniformChainBuilder) (round : Cutoff) : UniformRunner :=
  fun t D tape => uniformUsingAddressedFinalProjection makeChain round t D tape

private theorem addressedUniform_refines (makeChain : UniformChainBuilder)
    (sound : UniformChainBuilder.Sound makeChain) (round : Cutoff) {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let next := addressedUniform makeChain round T D tape
    let prior := measuredUniform makeChain round T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedFinalPullbacks.uniformBudget n := by
  obtain ⟨extra,bound,next⟩ := uniformUsingAddressedFinalProjection_charge makeChain sound round T D tape
  obtain ⟨oldFee,_,prior⟩ := uniformUsingMeasuredProjection_charge makeChain sound round T D tape
  simp only [addressedUniform,measuredUniform,next,prior,true_and]
  omega

private theorem projectWithWork_same_input {n m : ℕ} (decode : Flags m → (Flags n × ℕ) × ℕ)
    (work first last cap : ℕ) (next prior : Read (PhysicalBinaryVertexRounding.Result m))
    (same : next.1=prior.1) (paid : next.2≤prior.2+cap) :
    (projectWithWork decode work first last next).1=(projectWithWork decode work first last prior).1 ∧
      (projectWithWork decode work first last next).2 ≤ (projectWithWork decode work first last prior).2+cap := by
  refine ⟨?_,(projectWithWork_refines decode work first last next prior
    (congrArg (Option.map observeResult) same) paid).2⟩
  unfold projectWithWork
  rw [same]
  cases prior.1 <;> rfl

private theorem addressedWeightedFinal_refines (prepare : MeasuredPreparation) (fits : PreparationDimensions prepare)
    (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain) (round : Cutoff)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) :
    let next := addressedWeightedPreparation prepare (addressedUniform makeChain round) T D tape
    let prior := addressedWeightedPreparation prepare (measuredUniform makeChain round) T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedFinalPullbacks.uniformBudget (4*n^2) := by
  let formed := prepare D
  let r := formed.1.1
  let wide := AddressedFinalPullbacks.uniformBudget (4*n^2)
  let newRound := fun {m : ℕ} t (P : Input m) bits => addressedUniform makeChain round t P bits
  let oldRound := fun {m : ℕ} t (P : Input m) bits => measuredUniform makeChain round t P bits
  change (weightedWithAddressedPullbacks newRound T r formed.1.2 tape).1 =
    (weightedWithAddressedPullbacks oldRound T r formed.1.2 tape).1 ∧
    (weightedWithAddressedPullbacks newRound T r formed.1.2 tape).2+formed.2 ≤
      (weightedWithAddressedPullbacks oldRound T r formed.1.2 tape).2+formed.2+wide
  cases seen : r.reduced with
  | zero mask previous =>
    simp only [weightedWithAddressedPullbacks,seen]
    exact ⟨trivial,Nat.le_add_right _ _⟩
  | replicated weights counts replica refFee =>
    have clones := (fits D).2
    change cloneCount r.reduced ≤ 4*n^2 at clones
    rw [seen] at clones
    have size : (cloneList counts).length ≤ 4*n^2 := clones
    have comparison := addressedUniform_refines makeChain sound round T replica.input tape
    have fee : (newRound T replica.input tape).2 ≤ (oldRound T replica.input tape).2+wide :=
      comparison.2.trans (Nat.add_le_add_left (AddressedFinalPullbacks.uniformBudget_mono size) _)
    have confirmed := projectWithWork_same_input (AddressedProjectionPullbacks.sample r.prepared counts replica)
      (r.work+5) (formed.1.2+4) 0 wide (newRound T replica.input tape) (oldRound T replica.input tape) comparison.1 fee
    simp only [weightedWithAddressedPullbacks,seen]
    exact ⟨confirmed.1,by have spent := confirmed.2; omega⟩

private def addressedFinalSize (prepare : MeasuredPreparation) (residual : MeasuredResidual) (uniform : UniformRunner)
    {n : ℕ} (T : ℕ) (D : Input n) (tape : Bits) : Read (PhysicalBinaryVertexRounding.Result n) :=
  let ready := residual D
  let p := ready.1
  let result := projectWithWork (AddressedFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0
    (addressedWeightedPreparation prepare uniform T p.1.1.data tape)
  (result.1,result.2+ready.2)

def runnerUsingAddressedFinalPullbacks (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (round : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    Read (PhysicalIntegerRounding.Result n) :=
  let uniform : UniformRunner := fun t P bits => addressedUniform makeChain round t P bits
  let out := match mode with
    | .mass => addressedWeightedPreparation prepare uniform T D tape
    | .size => addressedFinalSize prepare residual uniform T D tape
  (out.1.map charge,out.2)

theorem runnerUsingAddressedFinalPullbacks_refines (prepare : MeasuredPreparation) (fits : PreparationDimensions prepare)
    (residual : MeasuredResidual) (sizeCap : ∀ {m : ℕ} (D : Input m), (residual D).1.1.1.size ≤ m)
    (makeChain : UniformChainBuilder) (sound : UniformChainBuilder.Sound makeChain)
    (round : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let next := runnerUsingAddressedFinalPullbacks prepare residual makeChain round mode T D tape
    let prior := runnerUsingAddressedWeightedPullbacks prepare residual makeChain round mode T D tape
    next.1=prior.1 ∧ next.2 ≤ prior.2+AddressedFinalPullbacks.finalBudget n := by
  cases mode with
  | mass =>
    have checked := addressedWeightedFinal_refines prepare fits makeChain sound round T D tape
    exact ⟨congrArg (Option.map charge) checked.1,
      checked.2.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  | size =>
    let p := (residual D).1
    let data := p.1.1.data
    let next := addressedWeightedPreparation prepare (addressedUniform makeChain round) T data tape
    let prior := addressedWeightedPreparation prepare (measuredUniform makeChain round) T data tape
    have checked := addressedWeightedFinal_refines prepare fits makeChain sound round T data tape
    have same : next.1=prior.1 := checked.1
    have grow : 4*p.1.1.size^2 ≤ 4*n^2 := by have fit := sizeCap D; change p.1.1.size ≤ n at fit; gcongr
    have paid : next.2 ≤ prior.2+AddressedFinalPullbacks.uniformBudget (4*n^2) :=
      checked.2.trans (Nat.add_le_add_left (AddressedFinalPullbacks.uniformBudget_mono grow) _)
    let lift := projectWithWork (AddressedFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0
    let oldLift := projectWithWork (MeasuredFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0
    have outer := projectWithWork_change_decoder (AddressedFinalPullbacks.heavy p.1.1)
      (MeasuredFinalPullbacks.heavy p.1.1) (p.1.2+5) (p.2+4) 0 (AddressedFinalPullbacks.heavyBudget n n) prior
      (fun mask => (AddressedFinalPullbacks.heavy_value p.1.1 mask).trans
        (MeasuredFinalPullbacks.heavy_value p.1.1 mask).symm)
      (fun mask => (AddressedFinalPullbacks.heavy_paid p.1.1 mask).trans
        (AddressedFinalPullbacks.heavyBudget_mono le_rfl (sizeCap D)))
    have inner := projectWithWork_same_input (AddressedFinalPullbacks.heavy p.1.1)
      (p.1.2+5) (p.2+4) 0 _ next prior same paid
    refine ⟨congrArg (Option.map charge) (inner.1.trans outer.1),?_⟩
    change (lift next).2+(residual D).2 ≤ (oldLift prior).2+(residual D).2+AddressedFinalPullbacks.finalBudget n
    have a : (lift next).2 ≤ (lift prior).2+AddressedFinalPullbacks.uniformBudget (4*n^2) := inner.2
    have b : (lift prior).2 ≤ (oldLift prior).2+AddressedFinalPullbacks.heavyBudget n n := outer.2
    unfold AddressedFinalPullbacks.finalBudget
    omega

theorem runnerUsingAddressedFinalPullbacks_result_paid (prepare : MeasuredPreparation) (residual : MeasuredResidual)
    (makeChain : UniformChainBuilder) (budget : ℕ → ℕ) (sound : UniformChainBuilder.Sound makeChain)
    (metered : UniformChainBuilder.Paid makeChain budget) (round : Cutoff) (paid : Cutoff.Accounted round)
    {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    (out : PhysicalIntegerRounding.Result n)
    (reached : (runnerUsingAddressedFinalPullbacks prepare residual makeChain round mode T D tape).1=some out) :
    out.paid ≤ (runnerUsingAddressedFinalPullbacks prepare residual makeChain round mode T D tape).2 := by
  let uniform : UniformRunner := fun t P bits => addressedUniform makeChain round t P bits
  have inner {m : ℕ} (t : ℕ) (P : Input m) (bits : Bits) : Accounted (uniform t P bits) := by
    obtain ⟨extra,_,same⟩ := uniformUsingAddressedFinalProjection_charge makeChain sound round t P bits
    change Accounted (uniformUsingAddressedFinalProjection makeChain round t P bits)
    rw [same]
    intro result reached
    exact (uniformWithBuilder_accounted makeChain budget sound metered round paid t P bits result reached).trans
      (Nat.le_add_right _ extra)
  have charged {m : ℕ} (r : Read (PhysicalBinaryVertexRounding.Result m)) (fee : ℕ) (work : Accounted r) :
      Accounted (r.1,r.2+fee) := fun result ran => (work result ran).trans (Nat.le_add_right _ fee)
  have weighted {m : ℕ} (T : ℕ) (P : Input m) (bits : Bits) :
      Accounted (addressedWeightedPreparation prepare uniform T P bits) :=
    charged _ _ (weightedWithAddressedPullbacks_accounted uniform inner T _ _ bits)
  cases mode
  · exact charge_accounted (weighted T D tape) reached
  · let ready := residual D
    have size : Accounted (addressedFinalSize prepare residual uniform T D tape) :=
      charged _ ready.2 (projectWithWork_accounted _ _ _ _ _ (weighted T ready.1.1.1.data tape))
    exact charge_accounted size reached

end DirectedFlowCutGap.PaidVertexRounding
