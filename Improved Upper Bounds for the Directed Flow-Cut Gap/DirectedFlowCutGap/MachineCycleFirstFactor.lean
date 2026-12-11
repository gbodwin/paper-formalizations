import DirectedFlowCutGap.MachineUniformCycleRecognition
import DirectedFlowCutGap.MachineCheckedInventoryFactorSearch
import DirectedFlowCutGap.MachineUniformCycleFactor
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Use the checked scalar calculation for a certified uniform cycle and the
existing addressed inventory search for every other decoded graph. -/
namespace DirectedFlowCutGap.MachineCycleFirstFactor

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackFactorSearch (Result)
open MeasuredFallbackFactorSearch.Result (factor calls setup trialWork)
open MachineGraphFactorSearch (Engine)

private def cycleFactor (n : ℕ) (f : Fraction) : ℕ × ℕ :=
  let vertices := BinaryNaturalView.encode n
  let calculated := MachineUniformCycleFactor.evaluate vertices.1 f.num f.den
  (calculated.1,vertices.2+calculated.2)

private theorem cycleFactor_value (n : ℕ) (f : Fraction) :
    (cycleFactor n f).1 = UniformRationalCycleFactor.exactFactor n (value f.num) (value f.den) := by
  let width := (BinaryNaturalView.encode n).1.length + f.num.length + f.den.length
  have fit1 : (BinaryNaturalView.encode n).1.length ≤ width := by unfold width; omega
  have fit2 : f.num.length ≤ width := by unfold width; omega
  have fit3 : f.den.length ≤ width := by unfold width; omega
  have seen := (MachineUniformCycleFactor.evaluate_spec fit1 fit2 fit3).1
  simpa only [cycleFactor,BinaryNaturalView.encode_value] using seen

private def cycleBudget (width : ℕ) : ℕ := 16*(width+1)^2+MachineUniformCycleFactor.budget width

private theorem cycleFactor_paid {n width : ℕ} (f : Fraction) (indexFit : n.size ≤ width)
    (fieldFits : StoredBounded f width) : (cycleFactor n f).2 ≤ cycleBudget width := by
  have nBits : (BinaryNaturalView.encode n).1.length ≤ width := by
    simpa only [BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using indexFit
  have calculated := (MachineUniformCycleFactor.evaluate_spec nBits fieldFits.1 fieldFits.2).2
  have prepared := (BinaryNaturalView.encode_paid n).trans (by
    gcongr : 16*(n.size+1)^2 ≤ 16*(width+1)^2)
  exact Nat.add_le_add prepared calculated

def runUsing {n : ℕ} (engine : Engine) (A : Adjacency n) (w : Weights n) : Result :=
  let recognized := MachineUniformCycleRecognition.certify n A w
  match recognized.1 with
  | some f =>
    let found := cycleFactor n f
    ⟨found.1,0,recognized.2+found.2+2,0⟩
  | none =>
    let found := MachineCheckedInventoryFactorSearch.runUsing engine A w
    ⟨found.factor,found.calls,recognized.2+found.setup+2,found.trialWork⟩

theorem runUsing_value {n : ℕ} (engine : Engine) (A : Adjacency n) (w : Weights n) :
    (runUsing engine A w).factor = RationalInstanceEdgeFactor.least A w := by
  unfold runUsing
  cases recognized : (MachineUniformCycleRecognition.certify n A w).1 with
  | none =>
    simp only [recognized]
    exact (congrArg Prod.fst (MachineCheckedInventoryFactorSearch.runUsing_same engine A w)).trans
      (MachineGraphFactorSearch.runWithEngine_exact engine A w)
  | some f =>
    rw [MachineUniformCycleRecognition.certify_value] at recognized
    simp only [MachineUniformCycleRecognition.certify_value,recognized,cycleFactor_value]
    exact UniformRationalCycleFactor.certificate_sound A w recognized

def budget (n width : ℕ) : ℕ := MachineUniformCycleRecognition.budget n width+cycleBudget width+2

theorem runUsing_paid {n width : ℕ} (engine : Engine) (A : Adjacency n) (w : Weights n)
    (indexFit : n.size ≤ width) (weightsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let now := runUsing engine A w
    let prior := MachineCheckedInventoryFactorSearch.runUsing engine A w
    now.setup+now.trialWork ≤ prior.setup+prior.trialWork+budget n width := by
  let recognized := MachineUniformCycleRecognition.certify n A w
  let prior := MachineCheckedInventoryFactorSearch.runUsing engine A w
  have recognizePaid : recognized.2 ≤ MachineUniformCycleRecognition.budget n width :=
    MachineUniformCycleRecognition.certify_paid A w indexFit (fun s t => weightsFit (s,t))
  simp only [runUsing,budget]
  cases found : recognized.1 with
  | none =>
    change recognized.2+prior.setup+2+prior.trialWork ≤ prior.setup+prior.trialWork+
      (MachineUniformCycleRecognition.budget n width+cycleBudget width+2)
    omega
  | some f =>
    have certified : UniformRationalCycleFactor.certificate n A w = some f :=
      (MachineUniformCycleRecognition.certify_value A w).symm.trans found
    obtain ⟨numFit,denFit⟩ := UniformRationalCycleFactor.certificate_width certified (fun s t => weightsFit (s,t))
    have paid := cycleFactor_paid f indexFit ⟨numFit,denFit⟩
    change recognized.2+(cycleFactor n f).2+2+0 ≤ _
    omega

theorem certified_paid {n width : ℕ} (engine : Engine) (A : Adjacency n) (w : Weights n) (f : Fraction)
    (found : (MachineUniformCycleRecognition.certify n A w).1 = some f) (indexFit : n.size ≤ width)
    (weightsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let result := runUsing engine A w
    result.calls = 0 ∧ result.trialWork = 0 ∧ result.setup ≤ budget n width := by
  have recognizePaid := MachineUniformCycleRecognition.certify_paid A w indexFit (fun s t => weightsFit (s,t))
  have certified : UniformRationalCycleFactor.certificate n A w = some f :=
    (MachineUniformCycleRecognition.certify_value A w).symm.trans found
  obtain ⟨numFit,denFit⟩ := UniformRationalCycleFactor.certificate_width certified (fun s t => weightsFit (s,t))
  have paid := cycleFactor_paid f indexFit ⟨numFit,denFit⟩
  simp only [runUsing,found,budget,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add recognizePaid paid) 2

def evaluateSource (source : Bits) : Option Result × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨_,A,w⟩ => runUsing (MachineCheckedTrialGraphFallback.engine source.length) A w),parsed.2)

theorem evaluateSource_value (source : Bits) :
    (evaluateSource source).1.map factor = (MeasuredRescaleWire.unpack source).map
      (fun ⟨_,A,w⟩ => RationalInstanceEdgeFactor.least A w) := by
  simp only [evaluateSource,MeasuredRescaleWire.unpackPaid_value,Option.map_map,Function.comp_def]
  congr 1
  funext parsed
  obtain ⟨n,A,w⟩ := parsed
  exact runUsing_value _ A w

theorem evaluateSource_certified {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n} {f : Fraction}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (certified : (MachineUniformCycleRecognition.certify n A w).1 = some f) :
    ∃ result : Result, (evaluateSource source).1 = some result ∧
      result.factor = RationalInstanceEdgeFactor.least A w ∧ result.calls = 0 ∧
      result.trialWork = 0 ∧ (evaluateSource source).2+result.setup ≤
        MeasuredRescaleWire.unpackBudget n source.length+budget n source.length := by
  let engine := MachineCheckedTrialGraphFallback.engine source.length
  let result := runUsing engine A w
  have bounds := MeasuredRescaleWire.unpack_fields decoded
  have indexFits : n.size ≤ source.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans bounds.1
  obtain ⟨calls,trial,setup⟩ := certified_paid engine A w f certified indexFits (fun e => bounds.2 e.1 e.2)
  have parsed := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value,decoded] at parsed
  have parseWork : (evaluateSource source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length := parsed
  refine ⟨result,?_,runUsing_value engine A w,calls,trial,Nat.add_le_add parseWork setup⟩
  simp only [evaluateSource,MeasuredRescaleWire.unpackPaid_value,decoded,Option.map_some,engine,result]

end DirectedFlowCutGap.MachineCycleFirstFactor
