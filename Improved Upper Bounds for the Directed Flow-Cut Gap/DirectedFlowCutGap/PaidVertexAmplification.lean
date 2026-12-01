import DirectedFlowCutGap.AddressedReverseSampleReadback
import DirectedFlowCutGap.AddressedSavedFrameStream
import DirectedFlowCutGap.PaidVertexSampling
import DirectedFlowCutGap.AddressedSampleFrameCodec
import DirectedFlowCutGap.AddressedSamplePayloadStore
import DirectedFlowCutGap.AddressedLiveSampleLoad
import DirectedFlowCutGap.AddressedMachineCutPrices
import DirectedFlowCutGap.MachineSamplePriceFold
import DirectedFlowCutGap.InputRationalComparisonOutput
/-! Accumulate the work of every attempted sample on the literal tape. -/
namespace DirectedFlowCutGap.PaidVertexAmplification

open BinaryArithmetic BinaryFractionalRows BinaryRational
open EncodedVertexSolver (Output)
open PhysicalCoverAccess (Read)
open PhysicalAmplifiedVertexSolver (Result)
open PackedWordPairTable (Extends)

def samples {A : Type} (one : Bits → Read ((A × ℕ) × Bits)) :
    (k : ℕ) → Bits → Read ((Fin k → A × ℕ) × Bits)
  | 0,tape => (some (Fin.elim0,tape),1)
  | k+1,tape =>
      let r : Read ((Fin (k+1) → A × ℕ) × Bits) := do
        let (first,rest) ← one tape
        let (later,suffix) ← samples one k rest
        pure (Fin.cons first later,suffix)
      (r.1,r.2+4)

theorem samples_value {A : Type} (one : Bits → Read ((A × ℕ) × Bits)) (k : ℕ) (tape : Bits) :
    (samples one k tape).1=PhysicalAmplifiedVertexSolver.samples (fun bits => (one bits).1) k tape := by
  induction k generalizing tape with
  | zero => rfl
  | succ k ih =>
      simp only [samples,PhysicalAmplifiedVertexSolver.samples, Read.bind_value]
      cases first : (one tape).1 with
      | none => rfl
      | some r =>
          rcases r with ⟨out,rest⟩
          simp only [Option.bind_some,← ih]
          cases (samples one k rest).1 <;> rfl

theorem samples_paid {A : Type} (one : Bits → Read ((A × ℕ) × Bits)) (budget k : ℕ)
    (paid : ∀ bits, (one bits).2 ≤ budget) (tape : Bits) :
    (samples one k tape).2 ≤ k*(budget+4)+1 := by
  induction k generalizing tape with
  | zero => simp [samples]
  | succ k ih =>
      let r : Read ((Fin (k+1) → A × ℕ) × Bits) := do
        let (first,rest) ← one tape
        let (later,suffix) ← samples one k rest
        pure (Fin.cons first later,suffix)
      have b : r.2 ≤ budget+(k*(budget+4)+1) := by
        apply Read.bind_bound (paid tape)
        rintro ⟨first,rest⟩ _
        refine (Read.bind_bound (r:=samples one k rest) (later:=0) (ih rest) ?_).trans_eq (Nat.add_zero _)
        rintro ⟨later,suffix⟩ _
        exact Nat.le_refl 0
      change r.2+4 ≤ _
      rw [Nat.succ_mul]
      omega

private def collectWithCharges {A : Type} {answers : ℕ → Type} (empty : answers 0)
    (prepend : ∀ k, A × ℕ → answers k → answers (k+1)) (one : Bits → Read ((A × ℕ) × Bits) × ℕ) :
    (k : ℕ) → Bits → Read (answers k × Bits) × ℕ
  | 0,tape => ((some (empty,tape),1),1)
  | k+1,tape =>
    let sample := one tape
    let head := sample.1
    match head.1 with
    | none =>
      let fee := BinaryNaturalOperations.add head.2 4
      ((none,fee.1),fee.2+4+sample.2)
    | some (first,rest) =>
      let tail := collectWithCharges empty prepend one k rest
      let prior := BinaryNaturalOperations.add head.2 tail.1.2
      let fee := BinaryNaturalOperations.add prior.1 4
      ((tail.1.1.map (fun (later,suffix) => (prepend k first later,suffix)),fee.1),
        tail.2+prior.2+fee.2+8+sample.2)

/-- Charge the binary sums of earlier sample work while walking one literal
tape. When a sample fails, its spent work is kept and later samples are skipped. -/
def samplesWithCharges {A : Type} (one : Bits → Read ((A × ℕ) × Bits)) :
    (k : ℕ) → Bits → Read ((Fin k → A × ℕ) × Bits) × ℕ :=
  collectWithCharges (answers := fun k => Fin k → A × ℕ) Fin.elim0
    (fun _ first later => Fin.cons (α := fun _ => A × ℕ) first later) (fun bits => (one bits,0))

private theorem collectWithCharges_refines {A : Type} {answers : ℕ → Type} (empty : answers 0)
    (prepend : ∀ k, A × ℕ → answers k → answers (k+1))
    (old new : Bits → Read ((A × ℕ) × Bits) × ℕ) (k : ℕ)
    (same : ∀ bits, (new bits).1=(old bits).1) (tape : Bits) :
    let before := collectWithCharges empty prepend old k tape
    let after := collectWithCharges empty prepend new k tape
    after.1=before.1 ∧ ∀ cap, (∀ bits, (new bits).2≤(old bits).2+cap) →
      after.2≤before.2+k*cap := by
  induction k generalizing tape with
  | zero => exact ⟨rfl,fun cap _ => by simp only [collectWithCharges,Nat.zero_mul,Nat.add_zero,le_refl]⟩
  | succ k ih =>
    simp only [collectWithCharges,same]
    cases (old tape).1.1 with
    | none =>
      refine ⟨rfl,fun cap paid => ?_⟩
      have head := paid tape
      dsimp only
      rw [Nat.succ_mul]
      omega
    | some answer =>
      obtain ⟨first,rest⟩ := answer
      have tail := ih rest
      dsimp only at tail ⊢
      rw [tail.1]
      refine ⟨rfl,fun cap paid => ?_⟩
      have head := paid tape
      have remaining := tail.2 cap paid
      rw [Nat.succ_mul]
      omega

private theorem collectWithCharges_child {A : Type} {answers : ℕ → Type} (empty : answers 0)
    (prepend : ∀ k, A × ℕ → answers k → answers (k+1))
    (old : Bits → Read ((A × ℕ) × Bits)) (new : Bits → Read ((A × ℕ) × Bits) × ℕ) (k : ℕ)
    (same : ∀ bits, (new bits).1=old bits) (tape : Bits) :
    let before := collectWithCharges empty prepend (fun bits => (old bits,0)) k tape
    let after := collectWithCharges empty prepend new k tape
    after.1=before.1 ∧ ∀ cap, (∀ bits, (new bits).2≤cap) → after.2≤before.2+k*cap := by
  obtain ⟨equal, charged⟩ := collectWithCharges_refines empty prepend (fun bits => (old bits,0)) new k same tape
  exact ⟨equal, fun cap fits => charged cap (fun bits => by simpa only [Nat.zero_add] using fits bits)⟩

private theorem bind_charge {A B : Type} (r : Read A) (k : A → Read B) :
    (r >>= k).2=r.2+(r.1.map fun a => (k a).2).getD 0 := by
  change (Read.bind r k).2=_
  unfold Read.bind
  cases r.1 <;> simp

theorem samplesWithCharges_reference {A : Type} (one : Bits → Read ((A × ℕ) × Bits))
    (k : ℕ) (tape : Bits) : (samplesWithCharges one k tape).1=samples one k tape := by
  induction k generalizing tape with
  | zero => rfl
  | succ k ih =>
    simp only [samplesWithCharges,collectWithCharges,samples,Read.bind_value,bind_charge]
    cases h : (one tape).1 with
    | none => simp only [Option.bind_none,Option.map_none,Option.getD_none,Nat.add_zero,
        BinaryNaturalOperations.add_value]
    | some item =>
      obtain ⟨first,rest⟩ := item
      have tail := ih rest
      simp only [samplesWithCharges] at tail
      simp only [Option.bind_some,Option.map_some,Option.getD_some,tail,
        BinaryNaturalOperations.add_value]
      cases (samples one k rest).1 with
      | none => simp only [Option.map_none,Option.bind_none,Option.getD_none,Nat.add_zero]
      | some item =>
        obtain ⟨later,suffix⟩ := item
        simp only [Option.map_some,Option.bind_some,Option.getD_some,Read.pure_value,Read.pure_charge,
          Nat.add_zero]

def sampleControlBudget {R : Type*} [Semiring R] (B : R) : R := 2*(BinaryRawRational.budget B+4)+8

open Polynomial in
theorem sampleControlBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (sampleControlBudget B).eval x=sampleControlBudget (B.eval x) := by
  simp only [sampleControlBudget,BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat]

private theorem samples_step_fee {A : Type} (one : Bits → Read ((A × ℕ) × Bits)) (k : ℕ) (tape : Bits) :
    (samples one (k+1) tape).2 =
      (one tape).2+((one tape).1.map fun out => (samples one k out.2).2).getD 0+4 := by
  simp only [samples,bind_charge]
  cases h : (one tape).1 with
  | none => rfl
  | some answer =>
    obtain ⟨first,rest⟩ := answer
    simp only [Option.map_some,Option.getD_some]
    cases (samples one k rest).1 <;> simp

theorem samplesWithCharges_paid {A : Type} (one : Bits → Read ((A × ℕ) × Bits))
    (k : ℕ) {B : ℕ} (tape : Bits) (width : ((samples one k tape).2+4).size ≤ B) :
    (samplesWithCharges one k tape).2 ≤ k*sampleControlBudget B+1 := by
  induction k generalizing tape with
  | zero => simp only [samplesWithCharges,collectWithCharges,Nat.zero_mul,Nat.zero_add,le_refl]
  | succ k ih =>
    let head := one tape
    let amount := (samples one (k+1) tape).2+4
    have fits {x : ℕ} (le : x ≤ amount) : x.size ≤ B :=
      (Nat.size_le_size le).trans width
    have h4 : (4 : ℕ).size ≤ B := fits (Nat.le_add_left _ _)
    have fee := samples_step_fee one k tape
    have hh : head.2.size ≤ B := fits (by
      change (one tape).2 ≤ (samples one (k+1) tape).2+4
      rw [fee]
      omega)
    simp only [samplesWithCharges,collectWithCharges]
    cases h : (one tape).1 with
    | none =>
      have step := BinaryNaturalOperations.add_paid hh h4
      change (BinaryNaturalOperations.add head.2 4).2+4 ≤ _
      simp only [sampleControlBudget,Nat.succ_mul]
      omega
    | some item =>
      obtain ⟨first,rest⟩ := item
      let tail := samplesWithCharges one k rest
      let sum := BinaryNaturalOperations.add head.2 tail.1.2
      have earlier : tail.1=samples one k rest := samplesWithCharges_reference one k rest
      have whole : (samples one (k+1) tape).2=head.2+tail.1.2+4 := by
        rw [fee,h,Option.map_some,Option.getD_some,earlier]
      have tailWidth : ((samples one k rest).2+4).size ≤ B := fits (by
        rw [← earlier]
        change tail.1.2+4 ≤ (samples one (k+1) tape).2+4
        rw [whole]
        omega)
      have chargeWidth : tail.1.2.size ≤ B := fits (by
        change tail.1.2 ≤ (samples one (k+1) tape).2+4
        rw [whole]
        omega)
      have sumWidth : sum.1.size ≤ B := by
        rw [show sum.1=head.2+tail.1.2 from BinaryNaturalOperations.add_value ..]
        apply fits
        change head.2+tail.1.2 ≤ (samples one (k+1) tape).2+4
        rw [whole]
        omega
      have a : sum.2 ≤ BinaryRawRational.budget B+4 := BinaryNaturalOperations.add_paid hh chargeWidth
      have b := BinaryNaturalOperations.add_paid sumWidth h4
      have remaining : tail.2 ≤ k*sampleControlBudget B+1 := ih rest tailWidth
      change tail.2+sum.2+(BinaryNaturalOperations.add sum.1 4).2+8 ≤ _
      rw [Nat.succ_mul]
      unfold sampleControlBudget at remaining ⊢
      omega

private structure SampleSummary (A : Type) where
  minimum : BinaryCutPriceSelection.Choice A × ℕ
  fees : ℕ × ℕ

private def Summary (A : Type) : ℕ → Type
  | 0 => Unit
  | _+1 => SampleSummary A

private def pushSummary {A : Type} (score : A → (Fraction × ℕ) × ℕ) :
    (k : ℕ) → A × ℕ → Summary A k → Summary A (k+1)
  | 0,first,_ => ⟨BinaryCutPriceSelection.minimumLast score first.1,(first.2,4)⟩
  | _+1,first,later =>
    let previous : SampleSummary A := later
    let total := BinaryNaturalOperations.add first.2 previous.fees.1
    ⟨BinaryCutPriceSelection.minimumPrepend score first.1 previous.minimum,
      (total.1,previous.fees.2+total.2+4)⟩

private def summarize {A : Type} (score : A → (Fraction × ℕ) × ℕ) :
    (k : ℕ) → (Fin k → A × ℕ) → Summary A k
  | 0,_ => ()
  | k+1,samples => pushSummary score k (samples 0) (summarize score k (Fin.tail samples))

private def collectSummariesWithWork {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (one : Bits → Read ((A × ℕ) × Bits) × ℕ) :
    (k : ℕ) → Bits → Read (Summary A k × Bits) × ℕ :=
  collectWithCharges () (pushSummary score) one

private def collectSummaries {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (one : Bits → Read ((A × ℕ) × Bits)) :
    (k : ℕ) → Bits → Read (Summary A k × Bits) × ℕ :=
  collectSummariesWithWork score (fun bits => (one bits,0))

private theorem summarize_cons {A : Type} (score : A → (Fraction × ℕ) × ℕ) (k : ℕ)
    (a : A × ℕ) (samples : Fin k → A × ℕ) :
    summarize score (k+1) (Fin.cons a samples)=pushSummary score k a (summarize score k samples) := by
  simp only [summarize,Fin.cons_zero,Fin.tail_cons]

private def sampleItemsWithWork {A : Type} (one : Bits → Read ((A × ℕ) × Bits) × ℕ) :
    (k : ℕ) → Bits → Read ((Fin k → A × ℕ) × Bits) × ℕ :=
  collectWithCharges (answers := fun k => Fin k → A × ℕ) Fin.elim0
    (fun _ first later => Fin.cons (α := fun _ => A × ℕ) first later) one

private theorem collectSummariesWithWork_reference {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (one : Bits → Read ((A × ℕ) × Bits) × ℕ) (k : ℕ) (tape : Bits) :
    let old := sampleItemsWithWork one k tape
    collectSummariesWithWork score one k tape =
      ((old.1.1.map (fun (items,suffix) => (summarize score k items,suffix)),old.1.2),old.2) := by
  induction k generalizing tape with
  | zero => rfl
  | succ k ih =>
    simp only [collectSummariesWithWork,sampleItemsWithWork,collectWithCharges]
    cases h : (one tape).1.1 with
    | none => rfl
    | some step =>
      obtain ⟨first,rest⟩ := step
      have tails := ih rest
      simp only [collectSummariesWithWork,sampleItemsWithWork] at tails
      dsimp only
      rw [tails]
      simp only [Option.map_map,Function.comp_def,summarize_cons]

private theorem collectSummaries_reference {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (one : Bits → Read ((A × ℕ) × Bits)) (k : ℕ) (tape : Bits) :
    let old := samplesWithCharges one k tape
    collectSummaries score one k tape =
      ((old.1.1.map (fun (items,suffix) => (summarize score k items,suffix)),old.1.2),old.2) := by
  exact collectSummariesWithWork_reference score (fun bits => (one bits,0)) k tape

private theorem summarize_minimum {A : Type} (score : A → (Fraction × ℕ) × ℕ) (k : ℕ)
    (samples : Fin (k+1) → A × ℕ) :
    ((summarize score (k+1) samples : SampleSummary A).minimum)=
      BinaryCutPriceSelection.minimumWithControl score k (fun i => (samples i).1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change BinaryCutPriceSelection.minimumPrepend score (samples 0).1
      (summarize score (k+1) (Fin.tail samples) : SampleSummary A).minimum =
      BinaryCutPriceSelection.minimumPrepend score (samples 0).1
        (BinaryCutPriceSelection.minimumWithControl score k (Fin.tail fun i => (samples i).1))
    rw [ih (Fin.tail samples)]
    rfl

private theorem summarize_fees {A : Type} (score : A → (Fraction × ℕ) × ℕ) (k : ℕ)
    (samples : Fin (k+1) → A × ℕ) :
    ((summarize score (k+1) samples : SampleSummary A).fees).1 = (List.ofFn fun i => (samples i).2).sum := by
  induction k with
  | zero => simp [summarize,pushSummary,List.ofFn_succ]
  | succ k ih =>
    change (BinaryNaturalOperations.add (samples 0).2
      (summarize score (k+1) (Fin.tail samples) : SampleSummary A).fees.1).1 = _
    rw [BinaryNaturalOperations.add_value,ih (Fin.tail samples)]
    conv_rhs => rw [List.ofFn_succ,List.sum_cons]
    rfl

def retainedFeeBudget {R : Type*} [Semiring R] (B : R) : R := BinaryRawRational.budget B+8

private theorem summarize_fee_work {A : Type} (score : A → (Fraction × ℕ) × ℕ) (k : ℕ)
    (samples : Fin (k+1) → A × ℕ) {B : ℕ}
    (fits : (List.ofFn fun i => (samples i).2).sum.size≤B) :
    (summarize score (k+1) samples : SampleSummary A).fees.2 ≤ (k+1)*retainedFeeBudget B := by
  induction k with
  | zero =>
    change 4≤1*retainedFeeBudget B
    simp only [retainedFeeBudget,Nat.one_mul]
    omega
  | succ k ih =>
    let tail : SampleSummary A := summarize score (k+1) (Fin.tail samples)
    have combined : (samples 0).2+tail.fees.1=(List.ofFn fun i => (samples i).2).sum := by
      rw [show tail.fees.1=(List.ofFn fun i => (Fin.tail samples i).2).sum from summarize_fees score k _]
      conv_rhs => rw [List.ofFn_succ,List.sum_cons]
      rfl
    have size_of {x : ℕ} (below : x≤(samples 0).2+tail.fees.1) : x.size≤B :=
      (Nat.size_le_size (below.trans_eq combined)).trans fits
    have left : (samples 0).2.size≤B := size_of (Nat.le_add_right _ _)
    have right : tail.fees.1.size≤B := size_of (Nat.le_add_left _ _)
    have previous : tail.fees.2≤(k+1)*retainedFeeBudget B := ih (Fin.tail samples) (by
      rw [← summarize_fees score k]
      exact right)
    have next := BinaryNaturalOperations.add_paid left right
    change tail.fees.2+(BinaryNaturalOperations.add (samples 0).2 tail.fees.1).2+4≤_
    rw [Nat.add_mul,Nat.one_mul]
    unfold retainedFeeBudget at previous ⊢
    omega

open Polynomial in
theorem retainedFeeBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (retainedFeeBudget B).eval x=retainedFeeBudget (B.eval x) := by
  simp only [retainedFeeBudget,BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat]

private def finishCalculated {n : ℕ} (extra setup dispatch readback paid : ℕ) (rest : Bits)
    (winner : BinaryCutPriceSelection.Choice (Output n)) : Read (Result n) :=
  let copy := 20*(extra+1)^2+5
  (some ⟨winner.value,rest,dispatch,readback,paid+winner.charge+20*(extra+1)^2+5+setup⟩,winner.charge+copy)

private def finishWithWinner {n : ℕ} (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits)
    (winner : BinaryCutPriceSelection.Choice (Output n)) : Read (Result n) :=
  finishCalculated extra setup dispatch readback (List.ofFn fun i => (cuts i).2).sum rest winner

private def finish {n : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits) : Read (Result n) :=
  let winner := BinaryCutPriceSelection.minimum (BinaryCutPriceSelection.cutScore costs) extra (fun i => (cuts i).1)
  finishWithWinner extra setup dispatch readback cuts rest winner

private def finishWithSelectionWork {n : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits) : Read (Result n) × ℕ :=
  let checked := BinaryCutPriceSelection.minimumWithControl
    (BinaryCutPriceSelection.cutScoreWithControl costs) extra (fun i => (cuts i).1)
  (finishWithWinner extra setup dispatch readback cuts rest checked.1,checked.2)

private theorem finishSelection_reference {n : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits) :
    (finishWithSelectionWork costs extra setup dispatch readback cuts rest).1 =
      finish costs extra setup dispatch readback cuts rest := by
  simp only [finishWithSelectionWork,finish,BinaryCutPriceSelection.minimumWithControl_value,
    BinaryCutPriceSelection.cutScore_control_value]

private theorem finishSelection_paid {n B : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits)
    (width : (finish costs extra setup dispatch readback cuts rest).2.size ≤ B) :
    (finishWithSelectionWork costs extra setup dispatch readback cuts rest).2 ≤
      BinaryCutPriceSelection.minimumControlBudget extra (BinaryCutPriceSelection.fieldControlBudget n) B := by
  let score := BinaryCutPriceSelection.cutScoreWithControl costs
  apply BinaryCutPriceSelection.minimumWithControl_paid score extra (fun i => (cuts i).1)
    (BinaryCutPriceSelection.cutScore_control_paid costs)
  simp only [score,BinaryCutPriceSelection.cutScore_control_value]
  apply (Nat.size_le_size ?_).trans width
  exact Nat.le_add_right _ _

private theorem finish_value {n : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits) :
    (finish costs extra setup dispatch readback cuts rest).1 =
      some ⟨(ChargedAmplification.select costs extra cuts).1,rest,dispatch,readback,
        (ChargedAmplification.select costs extra cuts).2+setup⟩ := rfl

private theorem finish_paid {n B : ℕ} (costs : Row n) (extra setup dispatch readback : ℕ)
    (cuts : Fin (extra+1) → Output n × ℕ) (rest : Bits)
    (positive : 1 ≤ B) (fits : ∀ i, StoredBounded (get costs i) B) :
    (finish costs extra setup dispatch readback cuts rest).2 ≤
      BinaryCutPriceSelection.selectionBound extra n B+(20*(extra+1)^2+5) := by
  have limit := (BinaryCutPriceSelection.minimum_charge
    (BinaryCutPriceSelection.cutScore costs) extra (fun i => (cuts i).1) (n*(B+1)+1) (sumBound n B)
    (fun i => BinaryCutPriceSelection.cutScore_charge costs (cuts i).1 positive fits)).2
  exact Nat.add_le_add_right limit _

def runWithPlan {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) :=
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let all := samples (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  let selected := all >>= fun (cuts,rest) => finish D.costs extra setup.paid dispatch readback cuts rest
  (selected.1,setup.paid+selected.2)

private theorem samples_result_paid {A : Type} (one : Bits → Read ((A × ℕ) × Bits))
    (paid : ∀ bits out, (one bits).1=some out → out.1.2 ≤ (one bits).2)
    (k : ℕ) (tape : Bits) {out : (Fin k → A × ℕ) × Bits} (reached : (samples one k tape).1=some out) :
    (List.ofFn fun i => (out.1 i).2).sum ≤ (samples one k tape).2 := by
  induction k generalizing tape with
  | zero => simp only [List.ofFn_zero,List.sum_nil,Nat.zero_le]
  | succ k ih =>
    simp only [samples,Read.bind_value,Read.pure_value] at reached
    cases seen : (one tape).1 with
    | none => simp only [seen,Option.bind_none,reduceCtorEq] at reached
    | some first =>
      obtain ⟨head,rest⟩ := first
      simp only [seen,Option.bind_some] at reached
      cases tail : (samples one k rest).1 with
      | none => simp only [tail,Option.bind_none,reduceCtorEq] at reached
      | some later =>
        obtain ⟨answer,suffix⟩ := later
        simp only [tail,Option.bind_some,Option.some.injEq] at reached
        obtain rfl := reached
        have chargeFirst := paid tape (head,rest) seen
        have chargeRest := ih rest tail
        simp only [List.ofFn_succ,List.sum_cons,Fin.cons_zero,Fin.cons_succ,samples_step_fee,seen,
          Option.map_some,Option.getD_some]
        exact (Nat.add_le_add chargeFirst chargeRest).trans (Nat.le_add_right _ _)

theorem runWithPlan_result_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (paid : ∀ T input bits result, (round T input bits).1=some result → result.paid ≤ (round T input bits).2)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (dispatch readback : ℕ) (tape : Bits)
    {out : Result n} (reached : (runWithPlan D round roundBound extra confidence plan dispatch readback tape).1=some out) :
    out.roundingAndSelection ≤ (runWithPlan D round roundBound extra confidence plan dispatch readback tape).2 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  let all := samples one (extra+1) tape
  let select (item : (Fin (extra+1) → Output n × ℕ) × Bits) :=
    finish D.costs extra setup.paid dispatch readback item.1 item.2
  change (Read.bind all select).1=some out at reached
  change out.roundingAndSelection ≤ setup.paid+(Read.bind all select).2
  cases seen : all.1 with
  | none => simp only [Read.bind,seen,reduceCtorEq] at reached
  | some items =>
    have billed := samples_result_paid one (PaidVertexSampling.fromPlan_result_paid D setup.costs round setup.trials
      (paid setup.trials) plan) (extra+1) tape seen
    simp only [Read.bind,seen,select,finish,finishWithWinner,finishCalculated,Option.some.injEq] at reached ⊢
    obtain rfl := reached
    dsimp only [all]
    omega

/-- Carry measured sample accumulation and the two outer binary sums
through the same amplification and selection execution. -/
def runWithPlanScalarWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let all := samplesWithCharges (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  let chosen : Read (Result n) := match all.1.1 with
    | none => Read.failure
    | some (cuts,rest) => finish D.costs extra setup.paid dispatch readback cuts rest
  let selected := BinaryNaturalOperations.add all.1.2 chosen.2
  let total := BinaryNaturalOperations.add setup.paid selected.1
  ((chosen.1,total.1),all.2+selected.2+total.2+8)

theorem runWithPlanScalarWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlanScalarWork D round roundBound extra confidence plan dispatch readback tape).1 =
      runWithPlan D round roundBound extra confidence plan dispatch readback tape := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let all := samples (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  simp only [runWithPlanScalarWork,runWithPlan,samplesWithCharges_reference,BinaryNaturalOperations.add_value,
    Read.bind_value,bind_charge]
  change
    (_,
      setup.paid+(all.2+(match all.1 with
        | none => (Read.failure : Read (Result n))
        | some (cuts,rest) => finish D.costs extra setup.paid dispatch readback cuts rest).2)) =
    (all.1.bind (fun (cuts,rest) => (finish D.costs extra setup.paid dispatch readback cuts rest).1),
      setup.paid+(all.2+(all.1.map (fun (cuts,rest) =>
        (finish D.costs extra setup.paid dispatch readback cuts rest).2)).getD 0))
  cases all.1 <;> rfl

theorem runWithPlanScalarWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (totalWidth : ((runWithPlan D round roundBound extra confidence plan dispatch readback tape).2+4).size ≤ B) :
    (runWithPlanScalarWork D round roundBound extra confidence plan dispatch readback tape).2 ≤
      (extra+2)*sampleControlBudget B+1 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  let all := samplesWithCharges one (extra+1) tape
  let chosen : Read (Result n) := match all.1.1 with
    | none => Read.failure
    | some (cuts,rest) => finish D.costs extra setup.paid dispatch readback cuts rest
  let selected := BinaryNaturalOperations.add all.1.2 chosen.2
  let total := BinaryNaturalOperations.add setup.paid selected.1
  have eq : total.1=(runWithPlan D round roundBound extra confidence plan dispatch readback tape).2 :=
    congrArg (fun r : Read (Result n) => r.2)
      (runWithPlanScalarWork_reference D round roundBound extra confidence plan dispatch readback tape)
  have projected : setup.paid+(all.1.2+chosen.2) =
      (runWithPlan D round roundBound extra confidence plan dispatch readback tape).2 :=
    by simpa only [total,selected,BinaryNaturalOperations.add_value] using eq
  have envelope {x : ℕ} (h : x ≤ setup.paid+(all.1.2+chosen.2)) : x.size ≤ B := by
    exact (Nat.size_le_size ((h.trans_eq projected).trans (Nat.le_add_right _ _))).trans totalWidth
  have left : all.1.2.size≤B := envelope (by omega)
  have right : chosen.2.size≤B := envelope (by omega)
  have selectedWidth : selected.1.size≤B := by
    rw [show selected.1=all.1.2+chosen.2 from BinaryNaturalOperations.add_value ..]
    exact envelope (Nat.le_add_left _ _)
  have setupWidth : setup.paid.size≤B := envelope (Nat.le_add_right _ _)
  have sampleWidth : ((samples one (extra+1) tape).2+4).size ≤ B := by
    have seen : all.1=samples one (extra+1) tape := samplesWithCharges_reference one _ _
    rw [← seen]
    apply (Nat.size_le_size ?_).trans totalWidth
    rw [← projected]
    omega
  have before : all.2 ≤ (extra+1)*sampleControlBudget B+1 :=
    samplesWithCharges_paid one (extra+1) tape sampleWidth
  have sum₁ : selected.2 ≤ BinaryRawRational.budget B+4 := BinaryNaturalOperations.add_paid left right
  have sum₂ : total.2 ≤ BinaryRawRational.budget B+4 := BinaryNaturalOperations.add_paid setupWidth selectedWidth
  change all.2+selected.2+total.2+8 ≤ _
  change _ ≤ ((extra+1)+1)*sampleControlBudget B+1
  rw [Nat.add_mul,Nat.one_mul]
  unfold sampleControlBudget at before ⊢
  omega

/-- Count the selected inputs and the binary fee sums in the same
successful amplifier. Failed tape walks never visit the selector. -/
def runWithPlanSelectionWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let all := samplesWithCharges (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  let chosen : Read (Result n) × ℕ := match all.1.1 with
    | none => (Read.failure,0)
    | some (cuts,rest) => finishWithSelectionWork D.costs extra setup.paid dispatch readback cuts rest
  let selected := BinaryNaturalOperations.add all.1.2 chosen.1.2
  let total := BinaryNaturalOperations.add setup.paid selected.1
  ((chosen.1.1,total.1),all.2+selected.2+total.2+8+chosen.2)

theorem runWithPlanSelectionWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).1 =
      (runWithPlanScalarWork D round roundBound extra confidence plan dispatch readback tape).1 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  simp only [runWithPlanSelectionWork,runWithPlanScalarWork]
  cases (samplesWithCharges one (extra+1) tape).1.1 with
  | none => rfl
  | some run =>
    obtain ⟨cuts,rest⟩ := run
    simp only [finishSelection_reference]

private def streamResult {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n) (extra dispatch readback : ℕ)
    (all : Read (Summary (Output n) (extra+1) × Bits) × ℕ) : Read (Result n) × ℕ :=
  let chosen : Read (Result n) × ℕ := match all.1.1 with
    | none => (Read.failure,0)
    | some (summary,rest) =>
      let data : SampleSummary (Output n) := summary
      (finishCalculated extra setup.paid dispatch readback data.fees.1 rest data.minimum.1,
        data.minimum.2+data.fees.2)
  let selected := BinaryNaturalOperations.add all.1.2 chosen.1.2
  let total := BinaryNaturalOperations.add setup.paid selected.1
  ((chosen.1.1,total.1),all.2+selected.2+total.2+8+chosen.2)

/-- Keep a successful suffix's minimum and total fee while unwinding the
tape walk. A failed suffix never scores the earlier samples. -/
def runWithPlanStreamWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let drawn := collectSummaries score (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  streamResult setup extra dispatch readback drawn

def runWithPlanRowWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let drawn := collectSummariesWithWork score (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan)
    (extra+1) tape
  streamResult setup extra dispatch readback drawn

theorem runWithPlanRowWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlanRowWork D round roundBound extra confidence plan dispatch readback tape).1 =
      (runWithPlanStreamWork D round roundBound extra confidence plan dispatch readback tape).1 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let before := collectSummaries score (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  let after := collectSummariesWithWork score (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan)
    (extra+1) tape
  have observed := collectWithCharges_child () (pushSummary score)
    (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan)
    (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan)
    (extra+1) (PaidVertexSampling.fromPlanWithSelectionWork_reference D setup.costs round setup.trials plan) tape
  have same : after.1=before.1 := observed.1
  change (streamResult setup extra dispatch readback after).1=(streamResult setup extra dispatch readback before).1
  simp only [streamResult,same]

theorem runWithPlanRowWork_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback cap : ℕ) (tape : Bits)
    (charged : let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
      ∀ bits, (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan bits).2≤cap) :
    (runWithPlanRowWork D round roundBound extra confidence plan dispatch readback tape).2 ≤
      (runWithPlanStreamWork D round roundBound extra confidence plan dispatch readback tape).2+(extra+1)*cap := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let before := collectSummaries score (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  let after := collectSummariesWithWork score (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan)
    (extra+1) tape
  have observed := collectWithCharges_child () (pushSummary score)
    (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan)
    (PaidVertexSampling.fromPlanWithSelectionWork D setup.costs round setup.trials plan)
    (extra+1) (PaidVertexSampling.fromPlanWithSelectionWork_reference D setup.costs round setup.trials plan) tape
  have same : after.1=before.1 := observed.1
  have paid : after.2≤before.2+(extra+1)*cap := observed.2 cap charged
  change (streamResult setup extra dispatch readback after).2≤(streamResult setup extra dispatch readback before).2+(extra+1)*cap
  simp only [streamResult,same]
  omega

theorem runWithPlanStreamWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlanStreamWork D round roundBound extra confidence plan dispatch readback tape).1 =
      (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).1 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  simp only [runWithPlanStreamWork,streamResult,runWithPlanSelectionWork,collectSummaries_reference]
  cases (samplesWithCharges one (extra+1) tape).1.1 with
  | none => rfl
  | some state =>
    obtain ⟨items,rest⟩ := state
    simp only [Option.map_some,summarize_fees,summarize_minimum,finishWithSelectionWork,finishWithWinner]

theorem runWithPlanStreamWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (fits : ∀ out ∈ (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).1.1,
      out.roundingAndSelection.size≤B) :
    (runWithPlanStreamWork D round roundBound extra confidence plan dispatch readback tape).2 ≤
      (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).2+
        (extra+1)*retainedFeeBudget B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  simp only [runWithPlanStreamWork,streamResult,runWithPlanSelectionWork,collectSummaries_reference]
  cases h : (samplesWithCharges one (extra+1) tape).1.1 with
  | none => exact Nat.le_add_right _ _
  | some state =>
    obtain ⟨items,rest⟩ := state
    let legacyFees := (List.ofFn fun i => (items i).2).sum
    let choice := (BinaryCutPriceSelection.minimumWithControl score extra (fun i => (items i).1)).1
    let observed : Result n := ⟨choice.value,rest,dispatch,readback,
      legacyFees+choice.charge+20*(extra+1)^2+5+setup.paid⟩
    have member : observed ∈ (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).1.1 := by
      change observed ∈ (match (samplesWithCharges one (extra+1) tape).1.1 with
        | none => (Read.failure,0)
        | some (cuts,suffix) => finishWithSelectionWork D.costs extra setup.paid dispatch readback cuts suffix).1.1
      rw [h]
      exact Option.mem_some_iff.mpr rfl
    have feeWidth : legacyFees.size≤B := by
      apply (Nat.size_le_size ?_).trans (fits observed member)
      dsimp only [observed]
      omega
    have fee := summarize_fee_work score extra items feeWidth
    dsimp only [score] at fee
    simp only [Option.map_some,summarize_fees,summarize_minimum,finishWithSelectionWork,finishWithWinner]
    omega

theorem runWithPlanSelectionWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (width : (runWithPlan D round roundBound extra confidence plan dispatch readback tape).2.size ≤ B) :
    (runWithPlanSelectionWork D round roundBound extra confidence plan dispatch readback tape).2 ≤
      (runWithPlanScalarWork D round roundBound extra confidence plan dispatch readback tape).2+
        BinaryCutPriceSelection.minimumControlBudget extra (BinaryCutPriceSelection.fieldControlBudget n) B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  let all := samplesWithCharges one (extra+1) tape
  simp only [runWithPlanSelectionWork,runWithPlanScalarWork]
  cases seen : all.1.1 with
  | none =>
    simp only [Nat.add_zero]
    exact Nat.le_add_right _ _
  | some run =>
    obtain ⟨cuts,rest⟩ := run
    simp only [finishSelection_reference]
    let chosen := finish D.costs extra setup.paid dispatch readback cuts rest
    have earlier : (samples one (extra+1) tape).1=some (cuts,rest) :=
      (congrArg Prod.fst (samplesWithCharges_reference one (extra+1) tape)).symm.trans seen
    have small : chosen.2 ≤ (runWithPlan D round roundBound extra confidence plan dispatch readback tape).2 := by
      simp only [runWithPlan,bind_charge]
      rw [show (samples one (extra+1) tape).1=some (cuts,rest) from earlier]
      simp only [Option.map_some,Option.getD_some]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
    exact Nat.add_le_add_left (finishSelection_paid D.costs extra setup.paid dispatch readback cuts rest
      ((Nat.size_le_size small).trans width)) _

theorem runWithPlan_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlan D round roundBound extra confidence plan dispatch readback tape).1 =
      PhysicalAmplifiedVertexSolver.runWithPlan D (fun T input tape => (round T input tape).1)
        roundBound extra confidence plan dispatch readback tape := by
  simp only [runWithPlan,PhysicalAmplifiedVertexSolver.runWithPlan,Read.bind_value,samples_value,
    PaidVertexSampling.fromPlan_value]
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PhysicalVertexSampling.fromPlanWith D setup.costs (fun T input tape => (round T input tape).1)
    setup.trials plan
  cases PhysicalAmplifiedVertexSolver.samples one (extra+1) tape with
  | none => rfl
  | some answer =>
      rcases answer with ⟨cuts,rest⟩
      exact finish_value _ _ _ _ _ _ _

theorem runWithPlan_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (dispatch readback sampleBudget : ℕ)
    (positive : 1 ≤ B) (fits : ∀ i, StoredBounded (get D.costs i) B) (tape : Bits)
    (each : let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
      ∀ bits, (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan bits).2 ≤ sampleBudget) :
    (runWithPlan D round roundBound extra confidence plan dispatch readback tape).2 ≤
      BinaryAmplificationPreparation.budget (n+B+roundBound+extra+confidence)+
        ((extra+1)*(sampleBudget+4)+1+(BinaryCutPriceSelection.selectionBound extra n B+(20*(extra+1)^2+5))) := by
  have setup := BinaryAmplificationPreparation.prepare_paid D.costs roundBound extra confidence fits
    (x := n+B+roundBound+extra+confidence) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold runWithPlan
  apply Nat.add_le_add setup
  apply Read.bind_bound (samples_paid _ sampleBudget (extra+1) each tape)
  rintro ⟨cuts,rest⟩ _
  exact finish_paid _ _ _ _ _ cuts rest positive fits

theorem samples_extra {A : Type} (old newer : Bits → Read ((A × ℕ) × Bits)) (cap k : ℕ) (tape : Bits)
    (same : ∀ bits, (newer bits).1=(old bits).1) (paid : ∀ bits, (newer bits).2 ≤ (old bits).2+cap) :
    (samples newer k tape).2 ≤ (samples old k tape).2+k*cap := by
  have sameSample : (fun bits => (newer bits).1)=(fun bits => (old bits).1) := funext same
  induction k generalizing tape with
  | zero => simp [samples]
  | succ k ih =>
      let rest (one : Bits → Read ((A × ℕ) × Bits)) (first : (A × ℕ) × Bits) :
          Read ((Fin (k+1) → A × ℕ) × Bits) := do
        let (later,suffix) ← samples one k first.2
        pure (Fin.cons first.1 later,suffix)
      have tail (first : (A × ℕ) × Bits) : (rest newer first).2 ≤ (rest old first).2+k*cap := by
        have result : (samples newer k first.2).1=(samples old k first.2).1 := by
          simp only [samples_value,sameSample]
        let keep (answer : (Fin k → A × ℕ) × Bits) : Read ((Fin (k+1) → A × ℕ) × Bits) :=
          pure (Fin.cons first.1 answer.1,answer.2)
        have h := PaidVertexSampling.bind_extra (e := 0) result (ih first.2)
          (f := keep) (g := keep) (fun _ _ => Nat.le_add_right _ _)
        exact h.trans_eq (Nat.add_zero _)
      have billed := PaidVertexSampling.bind_extra (same tape) (paid tape) (fun first _ => tail first)
      unfold samples
      simp only [Nat.succ_mul]
      change (newer tape >>= rest newer).2+4 ≤ (old tape >>= rest old).2+4+(k*cap+cap)
      omega

theorem runWithPlan_extra_on_rows {n : ℕ} (D : BinaryFractionalGuesses.Input n) (old newer : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (dispatch readback cap : ℕ) (tape : Bits)
    (same : ∀ T input bits, (newer T input bits).1=(old T input bits).1)
    (paid : let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
      ∀ rows, plan=.covers rows → ∀ y ∈ rows, ∀ bits,
        (newer setup.trials ⟨D.adjacency,y,setup.costs⟩ bits).2 ≤
          (old setup.trials ⟨D.adjacency,y,setup.costs⟩ bits).2+cap) :
    (runWithPlan D newer roundBound extra confidence plan dispatch readback tape).2 ≤
      (runWithPlan D old roundBound extra confidence plan dispatch readback tape).2+
        (extra+1)*(ChargedPhysicalVertexSolver.rowsCount plan*cap) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let sample (round : PaidVertexSampling.Runner n) := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  have sameRound : (fun t input bits => (newer t input bits).1)=(fun t input bits => (old t input bits).1) :=
    funext fun t => funext fun i => funext fun bits => same t i bits
  have sameOne (bits : Bits) : (sample newer bits).1=(sample old bits).1 := by
    simp only [sample,PaidVertexSampling.fromPlan_value,sameRound]
  have sampleSame : (fun bits => (sample newer bits).1)=(fun bits => (sample old bits).1) := funext sameOne
  have added (bits : Bits) : (sample newer bits).2 ≤
      (sample old bits).2+ChargedPhysicalVertexSolver.rowsCount plan*cap :=
    PaidVertexSampling.fromPlan_extra_on_rows D setup.costs old newer setup.trials cap plan bits same paid
  let oldAll := samples (sample old) (extra+1) tape
  let newAll := samples (sample newer) (extra+1) tape
  have identical : newAll.1=oldAll.1 := by
    simp only [newAll,oldAll,samples_value,sampleSame]
  have fee := samples_extra (sample old) (sample newer) _ (extra+1) tape sameOne added
  let finishRun : ((Fin (extra+1) → Output n × ℕ) × Bits) → Read (Result n) :=
    fun (cuts,rest) => finish D.costs extra setup.paid dispatch readback cuts rest
  have total := PaidVertexSampling.bind_extra (e := 0) (f := finishRun) (g := finishRun)
    identical fee (fun _ _ => Nat.le_add_right _ _)
  change setup.paid+(newAll >>= finishRun).2 ≤ setup.paid+(oldAll >>= finishRun).2+
    (extra+1)*(ChargedPhysicalVertexSolver.rowsCount plan*cap)
  simp only [Nat.add_zero] at total
  omega

theorem runWithPlan_extra {n : ℕ} (D : BinaryFractionalGuesses.Input n) (old newer : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (dispatch readback cap : ℕ) (tape : Bits)
    (same : ∀ T input bits, (newer T input bits).1=(old T input bits).1)
    (paid : ∀ T input bits, (newer T input bits).2 ≤ (old T input bits).2+cap) :
    (runWithPlan D newer roundBound extra confidence plan dispatch readback tape).2 ≤
      (runWithPlan D old roundBound extra confidence plan dispatch readback tape).2+
        (extra+1)*(ChargedPhysicalVertexSolver.rowsCount plan*cap) :=
  runWithPlan_extra_on_rows D old newer roundBound extra confidence plan dispatch readback cap tape same
    (fun _ _ _ _ bits => paid _ _ bits)

/-- Dispatch and readback headers are stored in the result. They do not
change the selected cut, unread tape, or work of the amplification stage. -/
theorem runWithPlan_phase {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (d r d' r' : ℕ) (tape : Bits) :
    let before := runWithPlan D round roundBound extra confidence plan d r tape
    let after := runWithPlan D round roundBound extra confidence plan d' r' tape
    after.1.map Result.roundingAndSelection=before.1.map Result.roundingAndSelection := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let one := PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan
  simp only [runWithPlan,Read.bind_value]
  cases (samples one (extra+1) tape).1 with
  | none => rfl
  | some state =>
    obtain ⟨_,_⟩ := state
    rfl

theorem runWithPlan_headers {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (roundBound extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (d r d' r' : ℕ) (tape : Bits) :
    let before := runWithPlan D round roundBound extra confidence plan d r tape
    let after := runWithPlan D round roundBound extra confidence plan d' r' tape
    (after.1.map Result.observe,after.2)=(before.1.map Result.observe,before.2) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs roundBound extra confidence
  let all := samples (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan) (extra+1) tape
  unfold runWithPlan
  dsimp only
  change (((all >>= fun (cuts,rest) => finish D.costs extra setup.paid d' r' cuts rest).1.map Result.observe),
      setup.paid+(all >>= fun (cuts,rest) => finish D.costs extra setup.paid d' r' cuts rest).2) =
    (((all >>= fun (cuts,rest) => finish D.costs extra setup.paid d r cuts rest).1.map Result.observe),
      setup.paid+(all >>= fun (cuts,rest) => finish D.costs extra setup.paid d r cuts rest).2)
  change (((Read.bind all _).1.map Result.observe),setup.paid+(Read.bind all _).2) =
    (((Read.bind all _).1.map Result.observe),setup.paid+(Read.bind all _).2)
  unfold Read.bind
  cases all.1 with
  | none => rfl
  | some data =>
    rcases data with ⟨cuts,rest⟩
    rfl


private abbrev StackedSummary (A : Type) := Read (Option (SampleSummary A) × Bits) × ℕ

private structure PendingSample (A : Type) where
  first : A × ℕ
  before : ℕ
  measured : ℕ

private def observeSummary {A : Type} (k : ℕ) : Summary A k → Option (SampleSummary A) :=
  match k with
  | 0 => fun _ => none
  | _+1 => some

private def observeSummaries {A : Type} (k : ℕ) (saved : Read (Summary A k × Bits) × ℕ) : StackedSummary A :=
  ((saved.1.1.map fun (s,tape) => (observeSummary k s,tape),saved.1.2),saved.2)

private def resumeSample {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (later : StackedSummary A) (saved : PendingSample A) : StackedSummary A :=
  let before := BinaryNaturalOperations.add saved.before later.1.2
  let fee := BinaryNaturalOperations.add before.1 4
  let updated := later.1.1.map fun (summary,tape) =>
    let current := match summary with
      | none => pushSummary score 0 saved.first ()
      | some prior => pushSummary score 1 saved.first prior
    (some current,tape)
  ((updated,fee.1),later.2+before.2+fee.2+8+saved.measured)

private def descendSamples {A : Type} (one : Bits → Read ((A × ℕ) × Bits) × ℕ) :
    ℕ → Bits → List (PendingSample A) → StackedSummary A × List (PendingSample A)
  | 0,tape,stack => (((some (none,tape),1),1),stack)
  | k+1,tape,stack =>
    let r := one tape
    match r.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add r.1.2 4
      (((none,fee.1),fee.2+4+r.2),stack)
    | some (first,rest) => descendSamples one k rest (⟨first,r.1.2,r.2⟩::stack)

private def sameShortTape : ℕ → Bits → Bits → Bool
  | _, [], [] => true
  | width+1, a::left, b::right => (a == b) && sameShortTape width left right
  | _, _, _ => false

private theorem sameShortTape_sound (width : ℕ) (left right : Bits) :
    sameShortTape width left right = true → left = right := by
  induction left generalizing width right with
  | nil =>
    cases right <;> cases width <;> simp [sameShortTape]
  | cons a rest ih =>
    cases right with
    | nil => cases width <;> simp [sameShortTape]
    | cons b suffix =>
      cases width with
      | zero => simp [sameShortTape]
      | succ width =>
        simp only [sameShortTape, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨same, words⟩
        exact congrArg₂ List.cons same (ih width suffix words)

private def reuseFirst {A : Type} (draw : Bits → A) (original : Bits) (result : A) (requested : Bits) : A :=
  if sameShortTape 64 requested original then result else draw requested

private theorem reuseFirst_eq {A : Type} (draw : Bits → A) (original : Bits) :
    reuseFirst draw original (draw original) = draw := by
  funext requested
  unfold reuseFirst
  split
  next same =>
    rw [sameShortTape_sound _ _ _ same]
  next => rfl

private def descendSamplesReusingFirst {A : Type} (one : Bits → Read ((A × ℕ) × Bits) × ℕ) :
    ℕ → Bits → List (PendingSample A) → StackedSummary A × List (PendingSample A)
  | 0, tape, stack => descendSamples one 0 tape stack
  | k+1, tape, stack =>
    let first := one tape
    match first.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.1.2 4
      (((none,fee.1),fee.2+4+first.2),stack)
    | some (item,rest) =>
      let read := reuseFirst one tape first
      descendSamples read k rest (⟨item,first.1.2,first.2⟩::stack)

/-- The compiled collector can reuse its first result when a later request has
exactly the same short tape. The comparison inspects at most 64 bits, and the
complete reference result, recorded work, and sample stack are unchanged. -/
@[csimp] private theorem descendSamples_compiler_eq : @descendSamples = @descendSamplesReusingFirst := by
  funext A one k tape stack
  cases k with
  | zero => rfl
  | succ k =>
    simp only [descendSamplesReusingFirst, descendSamples, reuseFirst_eq]

private theorem observe_resume {A : Type} (score : A → (Fraction × ℕ) × ℕ) (k : ℕ)
    (tail : Read (Summary A k × Bits) × ℕ) (saved : PendingSample A) :
    let before := BinaryNaturalOperations.add saved.before tail.1.2
    let fee := BinaryNaturalOperations.add before.1 4
    observeSummaries (k+1)
      ((tail.1.1.map (fun output => (pushSummary score k saved.first output.1,output.2)),fee.1),
        tail.2+before.2+fee.2+8+saved.measured)=resumeSample score (observeSummaries k tail) saved := by
  cases found : tail.1.1 with
  | none => simp only [observeSummaries,resumeSample,found,Option.map_none]
  | some data =>
    obtain ⟨value,rest⟩ := data
    cases k <;> simp only [observeSummaries,resumeSample,found,Option.map_some,observeSummary,pushSummary] <;> rfl

private theorem descend_samples_reference {A : Type} (score : A → (Fraction × ℕ) × ℕ)
    (one : Bits → Read ((A × ℕ) × Bits) × ℕ) (k : ℕ) (tape : Bits) (stack : List (PendingSample A)) :
    let done := descendSamples one k tape stack
    done.2.foldl (resumeSample score) done.1 =
      stack.foldl (resumeSample score) (observeSummaries k (collectSummariesWithWork score one k tape)) := by
  induction k generalizing tape stack with
  | zero => rfl
  | succ k ih =>
    simp only [descendSamples,collectSummariesWithWork,collectWithCharges]
    cases observed : (one tape).1.1 with
    | none => rfl
    | some step =>
      obtain ⟨first,rest⟩ := step
      have h := ih rest (⟨first,(one tape).1.2,(one tape).2⟩::stack)
      dsimp only [List.foldl_cons] at h
      dsimp only
      let tail := collectWithCharges () (pushSummary score) one k rest
      let saved : PendingSample A := ⟨first,(one tape).1.2,(one tape).2⟩
      have step := observe_resume score k tail saved
      dsimp only [tail,saved] at step
      rw [step]
      exact h

private def closeSummaries {A : Type} (saved : StackedSummary A) : Read (SampleSummary A × Bits) × ℕ :=
  ((saved.1.1.bind fun (summary,tape) => summary.map fun winner => (winner,tape),saved.1.2),saved.2)

private theorem close_observed {A : Type} (k : ℕ) (saved : Read (Summary A (k+1) × Bits) × ℕ) :
    closeSummaries (observeSummaries (k+1) saved)=saved := by
  unfold closeSummaries observeSummaries
  obtain ⟨⟨found,fee⟩,work⟩ := saved
  cases found <;> rfl

/-- Descend through the reached samples and their rows using explicit stacks.
The resume order and all earlier recorded fees are preserved. -/
def runWithPlanFrameStackWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let done := descendSamples one (extra+1) tape []
  streamResult setup extra dispatch readback (closeSummaries (done.2.foldl (resumeSample score) done.1))

theorem runWithPlanFrameStackWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape =
      runWithPlanRowWork D round draw extra confidence plan dispatch readback tape := by
  simp only [runWithPlanFrameStackWork,runWithPlanRowWork]
  rw [descend_samples_reference]
  simp only [List.foldl_nil,close_observed]
  congr 2
  funext bits
  exact PaidVertexSampling.fromPlanWithFrameStack_reference _ _ _ _ _ bits

theorem firstFrameSample_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    (PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan tape).1.2 ≤
      (runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape).1.2 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  simp only [runWithPlanFrameStackWork, descend_samples_reference, List.foldl_nil, close_observed]
  change (one tape).1.2 ≤
    (streamResult setup extra dispatch readback (collectSummariesWithWork score one (extra+1) tape)).1.2
  have first : (one tape).1.2 ≤ (collectSummariesWithWork score one (extra+1) tape).1.2 := by
    simp only [collectSummariesWithWork, collectWithCharges]
    cases (one tape).1.1 <;> simp only [BinaryNaturalOperations.add_value] <;> omega
  simp only [streamResult, BinaryNaturalOperations.add_value]
  omega


private theorem descend_sample_count {A : Type} (one : Bits → Read ((A × ℕ) × Bits) × ℕ)
    (k : ℕ) (tape : Bits) (stack : List (PendingSample A)) :
    (descendSamples one k tape stack).2.length ≤ stack.length+k := by
  induction k generalizing tape stack with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [descendSamples]
    cases (one tape).1.1 with
    | none => exact Nat.le_add_right _ _
    | some pair =>
      obtain ⟨first,rest⟩ := pair
      have remaining := ih rest (⟨first,(one tape).1.2,(one tape).2⟩::stack)
      simp only [List.length_cons] at remaining
      exact remaining.trans_eq (by omega)

open EncodedArrayStorage in
def sampleFrameCode {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : List (Instruction Unit) :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  EncodedFrameStack.trace (descendSamples one (extra+1) tape []).2

open EncodedArrayStorage in
theorem sampleFrameCode_bounds {n : ℕ} (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n)
    (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    let code := sampleFrameCode D round draw extra confidence plan tape
    fresh code≤2*(extra+1) ∧ code.length≤8*(extra+1) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let done := descendSamples one (extra+1) tape []
  obtain ⟨work,space⟩ := EncodedFrameStack.counts done.2
  have count : done.2.length ≤ extra+1 := by
    simpa only [done,List.length_nil,Nat.zero_add] using descend_sample_count one (extra+1) tape []
  exact ⟨space.trans_le (Nat.mul_le_mul_left _ count),work.trans_le (Nat.mul_le_mul_left _ count)⟩

theorem runWithPlanFrameStackWork_value {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    (runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape).1 =
      runWithPlan D round draw extra confidence plan dispatch readback tape := by
  rw [runWithPlanFrameStackWork_reference,runWithPlanRowWork_reference,runWithPlanStreamWork_reference,
    runWithPlanSelectionWork_reference,runWithPlanScalarWork_reference]

/-- Walk the explicit sample stack, charging addressed encoding and
readback of the reached cover rows in each sample. -/
def runWithPlanAddressedStackWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let done := descendSamples one (extra+1) tape []
  streamResult setup extra dispatch readback (closeSummaries (done.2.foldl (resumeSample score) done.1))

theorem runWithPlanAddressedStackWork_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
        (round setup.trials ⟨D.adjacency, y, setup.costs⟩ bits).1 = some out →
          out.paid ≤ (round setup.trials ⟨D.adjacency, y, setup.costs⟩ bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      ∀ bits, (PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan bits).1.2.size ≤ B) :
    let prior := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
    let actual := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      (extra+1)*BinaryRowFrameCodec.runBudget n (ChargedPhysicalVertexSolver.rowsCount plan) B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let before := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let after := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let cap := BinaryRowFrameCodec.runBudget n (ChargedPhysicalVertexSolver.rowsCount plan) B
  have each (bits : Bits) : (after bits).1 = (before bits).1 ∧ (after bits).2 ≤ (before bits).2+cap := by
    obtain ⟨work, paid, result⟩ :=
      PaidVertexSampling.fromPlanWithAddressedStack_refines D setup.costs round setup.trials plan bits accounted
    have estimated : work ≤ cap :=
      paid.trans (BinaryRowFrameCodec.runBudget_width_mono _ _ (width bits))
    have replaced : after bits = ((before bits).1, (before bits).2+work) := result
    rw [replaced]
    exact ⟨rfl, Nat.add_le_add_left estimated _⟩
  obtain ⟨same, measured⟩ := collectWithCharges_refines () (pushSummary score) before after
    (extra+1) (fun bits => (each bits).1) tape
  let seen := collectSummariesWithWork score after (extra+1) tape
  let old := collectSummariesWithWork score before (extra+1) tape
  have sameRead : seen.1 = old.1 := same
  have paid : seen.2 ≤ old.2+(extra+1)*cap := measured cap (fun bits => (each bits).2)
  simp only [runWithPlanAddressedStackWork, runWithPlanFrameStackWork, descend_samples_reference,
    List.foldl_nil, close_observed]
  change (streamResult setup extra dispatch readback seen).1 = (streamResult setup extra dispatch readback old).1 ∧
    (streamResult setup extra dispatch readback seen).2 ≤ (streamResult setup extra dispatch readback old).2+(extra+1)*cap
  simp only [streamResult, sameRead, true_and]
  omega

private def sampleWord {n : ℕ} (saved : PendingSample (Output n)) : AddressedSampleFrameCodec.Frame n :=
  ⟨saved.first.1,saved.first.2,saved.before,saved.measured⟩

private def wordSample {n : ℕ} (word : AddressedSampleFrameCodec.Frame n) : PendingSample (Output n) :=
  ⟨(word.output,word.selectedFee),word.sampleFee,word.measuredWork⟩

private theorem wordSample_sampleWord {n : ℕ} (saved : PendingSample (Output n)) :
    wordSample (sampleWord saved) = saved := by
  obtain ⟨⟨_,_⟩,_,_⟩ := saved
  rfl

private def SampleFits {n : ℕ} (B : ℕ) (saved : PendingSample (Output n)) : Prop :=
  saved.first.2.size ≤ B ∧ saved.before.size ≤ B ∧ saved.measured.size ≤ B

private theorem descend_sample_width {n B : ℕ}
    (one : Bits → Read ((Output n × ℕ) × Bits) × ℕ) (k : ℕ)
    (fields : ∀ bits item, (one bits).1.1 = some item →
      item.1.2.size ≤ B ∧ (one bits).1.2.size ≤ B ∧ (one bits).2.size ≤ B)
    (tape : Bits) (stack : List (PendingSample (Output n))) (fit : ∀ item ∈ stack, SampleFits B item) :
    ∀ item ∈ (descendSamples one k tape stack).2, SampleFits B item := by
  induction k generalizing tape stack with
  | zero => exact fit
  | succ k ih =>
    simp only [descendSamples]
    cases reached : (one tape).1.1 with
    | none => exact fit
    | some pair =>
      obtain ⟨first,rest⟩ := pair
      exact ih rest _ (by
        intro item member
        rcases List.mem_cons.mp member with rfl | prior
        · exact fields tape (first,rest) reached
        · exact fit item prior)

/-- Store the reached sample frames as binary words before resuming the
minimum selection. The active tape stays outside the saved frames. -/
def runWithAddressedSampleFrames {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let done := descendSamples one (extra+1) tape []
  let (saved, work) :=
    match AddressedSampleFrameCodec.run (done.2.map sampleWord) with
    | none => (done.2,0)
    | some (words, paid) => (words.map wordSample,paid)
  let result := streamResult setup extra dispatch readback
    (closeSummaries (saved.foldl (resumeSample score) done.1))
  (result.1,result.2+work)

theorem runWithAddressedSampleFrames_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
      ∀ bits item, (one bits).1.1 = some item →
        item.1.2.size ≤ B ∧ (one bits).1.2.size ≤ B ∧ (one bits).2.size ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ AddressedSampleFrameCodec.budget n (extra+1) B,
      runWithAddressedSampleFrames D round draw extra confidence plan dispatch readback tape =
        (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let done := descendSamples one (extra+1) tape []
  have reached := descend_sample_width one (extra+1) fields tape [] (by simp)
  have fit (word : AddressedSampleFrameCodec.Frame n) (mem : word ∈ done.2.map sampleWord) :
      word.selectedFee.size ≤ B ∧ word.sampleFee.size ≤ B ∧ word.measuredWork.size ≤ B := by
    obtain ⟨saved,seen,rfl⟩ := List.mem_map.mp mem
    exact reached saved seen
  obtain ⟨work,paid,decoded⟩ := AddressedSampleFrameCodec.run_spec (done.2.map sampleWord) fit
  have count : done.2.length ≤ extra+1 := by
    simpa only [List.length_nil, Nat.zero_add] using descend_sample_count one (extra+1) tape []
  refine ⟨work, ?_, ?_⟩
  · rw [List.length_map] at paid
    exact paid.trans (AddressedSampleFrameCodec.budget_count_mono n B count)
  · have saved : (done.2.map sampleWord).map wordSample = done.2 := by
      simp [List.map_map, Function.comp_def, wordSample_sampleWord]
    let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
    let finish (stack : List (PendingSample (Output n))) := streamResult setup extra dispatch readback
      (closeSummaries (stack.foldl (resumeSample score) done.1))
    change (let (stack, fee) := match AddressedSampleFrameCodec.run (done.2.map sampleWord) with
      | none => (done.2,0)
      | some (frames, charged) => (frames.map wordSample,charged)
      ((finish stack).1,(finish stack).2+fee)) = ((finish done.2).1,(finish done.2).2+work)
    simp only [decoded, saved]

private theorem firstAddressedSample_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
    let total := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    (one tape).1.2 ≤ total.1.2 ∧ (one tape).2 ≤ total.2 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let all := collectSummariesWithWork score one (extra+1) tape
  simp only [runWithPlanAddressedStackWork, descend_samples_reference, List.foldl_nil, close_observed]
  change (one tape).1.2 ≤ (streamResult setup extra dispatch readback all).1.2 ∧
    (one tape).2 ≤ (streamResult setup extra dispatch readback all).2
  have first : (one tape).1.2 ≤ all.1.2 ∧ (one tape).2 ≤ all.2 := by
    simp only [all, collectSummariesWithWork, collectWithCharges]
    cases (one tape).1.1 <;> simp only [BinaryNaturalOperations.add_value] <;> omega
  simp only [streamResult, BinaryNaturalOperations.add_value]
  omega

set_option maxHeartbeats 1050000 in
/-- The existing per-round accounting and a bound on the ordinary
amplifier's total work supply widths for all saved sample fields. -/
private theorem addressedSampleFields_fit {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
    ∀ bits item, (one bits).1.1 = some item →
      item.1.2.size ≤ B ∧ (one bits).1.2.size ≤ B ∧ (one bits).2.size ≤ B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  dsimp only
  intro bits item seen
  change (one bits).1.1 = some item at seen
  change item.1.2.size ≤ B ∧ (one bits).1.2.size ≤ B ∧ (one bits).2.size ≤ B
  obtain ⟨_,_,replaced⟩ := PaidVertexSampling.fromPlanWithAddressedStack_refines D setup.costs round setup.trials
    plan bits (fun _ _ _ _ bits _ h => accounted _ _ bits _ h)
  have sample : (one bits).1 = PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan bits := by
    have agree := congrArg Prod.fst replaced
    rw [PaidVertexSampling.fromPlanWithFrameStack_reference, PaidVertexSampling.fromPlanWithSelectionWork_reference] at agree
    exact agree
  have observed : (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan bits).1 = some item :=
    (congrArg Prod.fst sample).symm.trans seen
  have selected := PaidVertexSampling.fromPlan_result_paid D setup.costs round setup.trials
    (accounted setup.trials) plan bits observed
  rw [← sample] at selected
  let total := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
  have first : (one bits).1.2 ≤ total.1.2 ∧ (one bits).2 ≤ total.2 :=
    firstAddressedSample_paid D round draw extra confidence plan dispatch readback bits
  have totalPaid : total.1.2+total.2 ≤ B := paid bits
  exact ⟨(BinaryNaturalOperations.size_le_self _).trans (by omega),
    (BinaryNaturalOperations.size_le_self _).trans (by omega),
    (BinaryNaturalOperations.size_le_self _).trans (by omega)⟩

theorem runWithAddressedSampleFrames_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ AddressedSampleFrameCodec.budget n (extra+1) B,
      runWithAddressedSampleFrames D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) :=
  runWithAddressedSampleFrames_refines D round draw extra confidence plan dispatch readback tape
    (addressedSampleFields_fit D round draw extra confidence plan dispatch readback accounted paid)

private structure StoredSamples (n : ℕ) where
  summary : StackedSummary (Output n)
  store : BinaryPayloadTrie.Store
  work : ℕ

private def storeSamples {n : ℕ}
    (one : Bits → Read ((Output n × ℕ) × Bits) × ℕ) (score : Output n → (Fraction × ℕ) × ℕ) :
    ℕ → ℕ → BinaryPayloadTrie.Store → Bits → Option (StoredSamples n)
  | 0,_,store,tape => some ⟨((some (none,tape),1),1),store,0⟩
  | k+1,index,store,tape =>
    let sample := one tape
    match sample.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add sample.1.2 4
      some ⟨((none,fee.1),fee.2+4+sample.2),store,0⟩
    | some (first,rest) =>
      let key := DirectNaturalView.encode index
      let saved := AddressedSamplePayloadStore.save store key.1 (sampleWord ⟨first,sample.1.2,sample.2⟩)
      saved.1.bind fun next =>
        (storeSamples one score k (index+1) next rest).bind fun later =>
          let loaded := AddressedSamplePayloadStore.load n later.store key.1
          loaded.1.map fun restored => ⟨resumeSample score later.summary (wordSample restored),later.store,
            key.2+saved.2+later.work+loaded.2+8⟩

private def storeSampleBudget {R : Type*} [Semiring R] (n width fees : R) : R :=
  16*(width+1)^2 + AddressedSamplePayloadStore.saveBudget n width fees +
    AddressedSamplePayloadStore.loadBudget n width fees + 8

def directSampleStorageBudget {R : Type*} [Semiring R] (n count fees : R) : R :=
  count * storeSampleBudget n count fees + 16*(count+1)^2+4

theorem directSampleStorageBudget_mono {n n' count count' fees fees' : ℕ}
    (dimension : n ≤ n') (samples : count ≤ count') (width : fees ≤ fees') :
    directSampleStorageBudget n count fees ≤ directSampleStorageBudget n' count' fees' := by
  unfold directSampleStorageBudget storeSampleBudget AddressedSamplePayloadStore.saveBudget
    AddressedSamplePayloadStore.loadBudget AddressedSampleFrameCodec.payloadBudget AddressedSampleFrameCodec.payloadWidth
    BinaryPayloadTrie.writeBudget BinaryPayloadTrie.readBudget BinaryRowFrameCodec.budget AddressedRowFrameWords.width
  gcongr

open Polynomial in
theorem directSampleStorageBudget_eval (n count fees : Polynomial ℕ) (x : ℕ) :
    (directSampleStorageBudget n count fees).eval x = directSampleStorageBudget (n.eval x) (count.eval x) (fees.eval x) := by
  simp [directSampleStorageBudget, storeSampleBudget, AddressedSamplePayloadStore.saveBudget,
    AddressedSamplePayloadStore.loadBudget, AddressedSampleFrameCodec.payloadBudget, AddressedSampleFrameCodec.payloadWidth,
    BinaryPayloadTrie.writeBudget, BinaryPayloadTrie.readBudget, BinaryRowFrameCodec.budget, AddressedRowFrameWords.width]

set_option maxHeartbeats 1500000 in
private theorem storeSamples_spec {n B D : ℕ}
    (one : Bits → Read ((Output n × ℕ) × Bits) × ℕ) (score : Output n → (Fraction × ℕ) × ℕ)
    (fields : ∀ tape item, (one tape).1.1 = some item →
      item.1.2.size ≤ B ∧ (one tape).1.2.size ≤ B ∧ (one tape).2.size ≤ B)
    (k index : ℕ) (store : BinaryPayloadTrie.Store) (tape : Bits)
    (range : index+k ≤ BinaryArithmetic.value store.next) (indices : index+k ≤ D)
    (extent : store.next.length ≤ D) :
    ∃ result : StoredSamples n, storeSamples one score k index store tape = some result ∧
      result.summary = observeSummaries k (collectSummariesWithWork score one k tape) ∧
      result.store.next = store.next ∧ result.work ≤ k*storeSampleBudget n D B ∧
      ∀ query, BinaryArithmetic.value query < index ∨ index+k ≤ BinaryArithmetic.value query →
        (BinaryPayloadTrie.read result.store query).1 = (BinaryPayloadTrie.read store query).1 := by
  induction k generalizing index store tape with
  | zero => exact ⟨_,rfl,rfl,rfl,by simp,fun _ _ => rfl⟩
  | succ k ih =>
    cases reached : (one tape).1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add (one tape).1.2 4
      refine ⟨⟨((none,fee.1),fee.2+4+(one tape).2),store,0⟩,?_,?_,rfl,Nat.zero_le _,fun _ _ => rfl⟩
      · simp only [storeSamples, reached, fee]
      · simp only [collectSummariesWithWork,collectWithCharges,reached,observeSummaries,Option.map_none,fee]
    | some item =>
      obtain ⟨first,rest⟩ := item
      let pending : PendingSample (Output n) := ⟨first,(one tape).1.2,(one tape).2⟩
      let frame := sampleWord pending
      let key := DirectNaturalView.encode index
      have keyValue : BinaryArithmetic.value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,BinaryArithmetic.value_bits]
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : BinaryArithmetic.value key.1 < BinaryArithmetic.value store.next := by
        rw [keyValue]
        omega
      have fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B :=
        fields tape (first,rest) reached
      obtain ⟨next,saved,unchanged,savePaid,entries⟩ :=
        AddressedSamplePayloadStore.save_spec store key.1 frame (B := B) keyRange extent keyWidth fits
      have nextRange : index+1+k ≤ BinaryArithmetic.value next.next := by
        rw [unchanged]
        omega
      obtain ⟨later,descended,summary,retained,laterPaid,untouched⟩ :=
        ih (index+1) next rest nextRange (by omega) (by rwa [unchanged])
      have slot : (BinaryPayloadTrie.read later.store key.1).1 =
          some (AddressedSampleFrameCodec.writePayload frame).1 := by
        rw [untouched key.1 (Or.inl (by rw [keyValue]; omega)),entries,ite_eq_left rfl]
      obtain ⟨loaded,loadPaid⟩ := AddressedSamplePayloadStore.load_spec later.store key.1 frame keyWidth slot fits
      let work := key.2+(AddressedSamplePayloadStore.save store key.1 frame).2+later.work+
        (AddressedSamplePayloadStore.load n later.store key.1).2+8
      refine ⟨⟨resumeSample score later.summary pending,later.store,work⟩,?_,?_,
        retained.trans unchanged,?_,?_⟩
      · simp only [storeSamples,reached]
        change (AddressedSamplePayloadStore.save store key.1 frame).1.bind _ = _
        rw [saved,Option.bind_some,descended,Option.bind_some,loaded,Option.map_some]
        change some (⟨resumeSample score later.summary (wordSample (sampleWord pending)),later.store,work⟩ : StoredSamples n) = _
        rw [wordSample_sampleWord]
      · rw [show later.summary = _ from summary]
        simp only [collectSummariesWithWork,collectWithCharges,reached]
        exact (observe_resume score k (collectSummariesWithWork score one k rest) pending).symm
      · dsimp only [work]
        rw [Nat.succ_mul]
        change _ ≤ k*storeSampleBudget n D B + (16*(D+1)^2 + AddressedSamplePayloadStore.saveBudget n D B +
          AddressedSamplePayloadStore.loadBudget n D B + 8)
        omega
      · intro query outside
        have earlier : BinaryArithmetic.value query < index+1 ∨
            index+1+k ≤ BinaryArithmetic.value query := by omega
        have different : BinaryArithmetic.value query ≠ BinaryArithmetic.value key.1 := by
          rw [keyValue]
          omega
        exact (untouched query earlier).trans (by rw [entries,ite_eq_right different])

/-- Each successful sample is saved before the next request. The final fold
loads those addresses in reverse visit order and keeps no typed sample list. -/
def runWithDirectSampleStorage {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let extent := DirectNaturalView.encode (extra+1)
  let root : BinaryPayloadTrie.Store := ⟨extent.1,.empty⟩
  match storeSamples one score (extra+1) 0 root tape with
  | none => ((none,0),extent.2+4)
  | some saved =>
    let result := streamResult setup extra dispatch readback (closeSummaries saved.summary)
    (result.1,result.2+saved.work+extent.2+4)

set_option maxHeartbeats 1200000 in
theorem runWithDirectSampleStorage_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
      ∀ tape item, (one tape).1.1 = some item →
        item.1.2.size ≤ B ∧ (one tape).1.2.size ≤ B ∧ (one tape).2.size ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ directSampleStorageBudget n (extra+1) B,
      runWithDirectSampleStorage D round draw extra confidence plan dispatch readback tape =
        (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let extent := DirectNaturalView.encode (extra+1)
  let root : BinaryPayloadTrie.Store := ⟨extent.1,.empty⟩
  have range : 0+(extra+1) ≤ BinaryArithmetic.value root.next := by
    simp only [root,extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,
      BinaryArithmetic.value_bits,Nat.zero_add,le_rfl]
  have width : root.next.length ≤ extra+1 := by
    simpa only [root,extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len]
      using BinaryNaturalOperations.size_le_self (extra+1)
  have extentPaid : extent.2 ≤ 16*(extra+2)^2 := by
    change (DirectNaturalView.encode (extra+1)).2 ≤ _
    rw [DirectNaturalView.encode_eq]
    have plusOne : (extra+1).size+1 ≤ extra+2 := by
      have h := BinaryNaturalOperations.size_le_self (extra+1)
      omega
    exact (BinaryNaturalView.encode_paid (extra+1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plusOne 2))
  obtain ⟨result,found,summary,_,paid,_⟩ := storeSamples_spec (B := B) (D := extra+1) one score fields (extra+1) 0 root tape range
    (by simp) width
  let observed := observeSummaries (extra+1) (collectSummariesWithWork score one (extra+1) tape)
  let expected := streamResult setup extra dispatch readback (closeSummaries observed)
  have previous : runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape = expected := by
    let done := descendSamples one (extra+1) tape []
    change streamResult setup extra dispatch readback (closeSummaries (done.2.foldl (resumeSample score) done.1)) = _
    rw [descend_samples_reference score one (extra+1) tape []]
    rfl
  have countWidth : extra+1+1 = extra+2 := by omega
  refine ⟨result.work+extent.2+4,by unfold directSampleStorageBudget; rw [countWidth]; omega,?_⟩
  rw [previous,runWithDirectSampleStorage,found]
  let actual := streamResult setup extra dispatch readback (closeSummaries result.summary)
  have equal : actual = expected := congrArg
    (fun seen : StackedSummary (Output n) => streamResult setup extra dispatch readback (closeSummaries seen)) summary
  change (actual.1,actual.2+result.work+extent.2+4) = _
  rw [equal]
  exact Prod.ext rfl (by omega)

theorem runWithDirectSampleStorage_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ directSampleStorageBudget n (extra+1) B,
      runWithDirectSampleStorage D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) :=
  runWithDirectSampleStorage_refines D round draw extra confidence plan dispatch readback tape
    (addressedSampleFields_fit D round draw extra confidence plan dispatch readback accounted paid)

theorem runWithDirectSampleStorage_frames_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithAddressedSampleFrames D round draw extra confidence plan dispatch readback tape
    let actual := runWithDirectSampleStorage D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+directSampleStorageBudget n (extra+1) B := by
  obtain ⟨oldFee,_,oldResult⟩ := runWithAddressedSampleFrames_refines_of_paid
    D round draw extra confidence plan dispatch readback tape accounted paid
  obtain ⟨newFee,payment,newResult⟩ := runWithDirectSampleStorage_refines_of_paid
    D round draw extra confidence plan dispatch readback tape accounted paid
  dsimp only
  rw [oldResult,newResult]
  exact ⟨rfl,by dsimp only; omega⟩

private structure StoredLiveSamples (n : ℕ) where
  summary : StackedSummary (Output n)
  arena : AddressedLiveSampleStore.Arena
  work : ℕ

private def storeLiveSamples {n : ℕ}
    (one : Bits → Read ((Output n × ℕ) × Bits) × ℕ) (score : Output n → (Fraction × ℕ) × ℕ) :
    ℕ → ℕ → AddressedLiveSampleStore.Arena → Bits → Option (StoredLiveSamples n)
  | 0,_,arena,tape => some ⟨((some (none,tape),1),1),arena,0⟩
  | k+1,index,arena,tape =>
    let reached := one tape
    match reached.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add reached.1.2 4
      some ⟨((none,fee.1),fee.2+4+reached.2),arena,0⟩
    | some (first,rest) =>
      let key := DirectNaturalView.encode index
      let saved := AddressedLiveSampleStore.save arena key.1 (sampleWord ⟨first,reached.1.2,reached.2⟩) rest
      saved.1.bind fun next =>
        (storeLiveSamples one score k (index+1) next rest).bind fun later =>
          let loaded := AddressedLiveSampleLoad.load n later.arena key.1 rest
          loaded.1.map fun (frame,returned) =>
            ⟨resumeSample score later.summary (wordSample frame),returned,key.2+saved.2+later.work+loaded.2+8⟩

private def liveSampleSpan {R : Type*} [Semiring R] (n D B : R) : R :=
  10*D+2*AddressedSampleFrameCodec.payloadWidth n B+10

private def liveExecutionBudget {R : Type*} [Semiring R] (controls H steps : R) : R :=
  let rate := controls+16+128
  rate*steps*((H+1)+H+2*steps+1)^2+rate*((H+1)+steps+1)*(H+steps+1)

private def liveWriteBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  let steps := 49*D+36
  let width := AddressedSampleFrameCodec.payloadWidth n B
  AddressedSampleFrameCodec.payloadBudget n B+64*H^3+8*D+17+
    liveExecutionBudget 103 H steps+(steps+1)*(103+16+4)+width+BinaryRawRational.budget W+4

private def liveReadBudget {R : Type*} [Semiring R] (n D B H : R) : R :=
  let width := AddressedSampleFrameCodec.payloadWidth n B
  let steps := 7*D+4*width+6
  64*H^3+8*D+13+liveExecutionBudget 19 H steps+
    2*(steps+1)+4*width+8+AddressedSampleFrameCodec.payloadBudget n B

private def liveSampleBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  16*(D+1)^2+liveWriteBudget n D B H W+liveReadBudget n D B H+8

set_option maxHeartbeats 2600000 in
private theorem storeLiveSamples_spec {n B D H W : ℕ}
    (one : Bits → Read ((Output n × ℕ) × Bits) × ℕ) (score : Output n → (Fraction × ℕ) × ℕ)
    (fields : ∀ tape item, (one tape).1.1 = some item →
      item.1.2.size ≤ B ∧ (one tape).1.2.size ≤ B ∧ (one tape).2.size ≤ B)
    (k index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (represented : arena.Represents logical)
    (range : index+k ≤ BinaryArithmetic.value logical.next) (indices : index+k ≤ D) (extent : logical.next.length ≤ D)
    (heapRoom : arena.memory.heap.length+k*liveSampleSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+k*AddressedSampleFrameCodec.payloadWidth n B ≤ W) :
    ∃ (result : StoredLiveSamples n) (returned : BinaryPayloadTrie.Store),
      storeLiveSamples one score k index arena tape = some result ∧
      result.summary = observeSummaries k (collectSummariesWithWork score one k tape) ∧
      result.arena.Represents returned ∧ returned.next = logical.next ∧
      result.arena.memory.heap.length ≤ arena.memory.heap.length+k*liveSampleSpan n D B ∧
      result.arena.payloadTotal ≤ arena.payloadTotal+k*AddressedSampleFrameCodec.payloadWidth n B ∧
      result.work ≤ k*liveSampleBudget n D B H W ∧
      ∀ query, BinaryArithmetic.value query < index ∨ index+k ≤ BinaryArithmetic.value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  induction k generalizing index arena logical tape with
  | zero => exact ⟨_,logical,rfl,rfl,represented,rfl,by simp,by simp,by simp,fun _ _ => rfl⟩
  | succ k ih =>
    cases reached : (one tape).1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add (one tape).1.2 4
      refine ⟨⟨((none,fee.1),fee.2+4+(one tape).2),arena,0⟩,logical,?_,?_,represented,rfl,
        Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
      · simp only [storeLiveSamples,reached,fee]
      · simp only [collectSummariesWithWork,collectWithCharges,reached,observeSummaries,Option.map_none,fee]
    | some item =>
      obtain ⟨first,rest⟩ := item
      let pending : PendingSample (Output n) := ⟨first,(one tape).1.2,(one tape).2⟩
      let frame := sampleWord pending
      let key := DirectNaturalView.encode index
      let P := AddressedSampleFrameCodec.payloadWidth n B
      let span := liveSampleSpan n D B
      have spanEq : span = 10*D+2*P+10 := rfl
      have keyValue : BinaryArithmetic.value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,BinaryArithmetic.value_bits]
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : BinaryArithmetic.value key.1 < BinaryArithmetic.value logical.next := by
        rw [keyValue]
        omega
      have fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B :=
        fields tape (first,rest) reached
      obtain ⟨next,logicalNext,stored,tracks,agrees,_,writeSize,writeWords,savePaid⟩ :=
        AddressedLiveSampleStore.save_spec represented key.1 frame rest keyRange extent keyWidth fits
      obtain ⟨updated,typedSaved,unchanged,_,entries⟩ :=
        AddressedSamplePayloadStore.save_spec logical key.1 frame keyRange extent keyWidth fits
      have equalStores : logicalNext = updated := Option.some.inj (agrees.symm.trans typedSaved)
      subst logicalNext
      change arena.memory.heap.length+(k+1)*span ≤ H at heapRoom
      change arena.payloadTotal+(k+1)*P ≤ W at wordRoom
      change next.memory.heap.length ≤ arena.memory.heap.length+2*D+2*P+3+6*D+6 at writeSize
      change next.payloadTotal ≤ arena.payloadTotal+P at writeWords
      rw [Nat.succ_mul] at heapRoom wordRoom
      have nextRange : index+1+k ≤ BinaryArithmetic.value updated.next := by rw [unchanged]; omega
      have nextHeap : next.memory.heap.length+k*span ≤ H := by omega
      have nextWords : next.payloadTotal+k*P ≤ W := by omega
      obtain ⟨later,after,descended,summary,representedAfter,retained,heapSize,wordsSize,laterPaid,untouched⟩ :=
        ih (index+1) next updated rest tracks nextRange (by omega) (by rwa [unchanged]) nextHeap nextWords
      have slot : (BinaryPayloadTrie.read after key.1).1 = some (AddressedSampleFrameCodec.writePayload frame).1 := by
        rw [untouched key.1 (Or.inl (by rw [keyValue]; omega)),entries,ite_eq_left rfl]
      obtain ⟨final,loaded,representedFinal,_,readSize,readWords,loadPaid⟩ :=
        AddressedLiveSampleLoad.load_spec representedAfter key.1 frame rest keyWidth slot fits
      change later.arena.memory.heap.length ≤ next.memory.heap.length+k*span at heapSize
      change later.arena.payloadTotal ≤ next.payloadTotal+k*P at wordsSize
      change final.memory.heap.length ≤ later.arena.memory.heap.length+2*D+1 at readSize
      have beforeWrite : arena.memory.heap.length+2*D+2*P+3 ≤ H := by omega
      have beforeRead : later.arena.memory.heap.length+2*D+1 ≤ H := by omega
      have countedWords : arena.payloadTotal+P ≤ W := by omega
      have saveLimit := savePaid.trans (show _ ≤ liveWriteBudget n D B H W from by
        change liveWriteBudget n D B (arena.memory.heap.length+2*D+2*P+3) (arena.payloadTotal+P) ≤ _
        unfold liveWriteBudget liveExecutionBudget BinaryRawRational.budget
        dsimp only
        gcongr)
      have loadLimit := loadPaid.trans (show _ ≤ liveReadBudget n D B H from by
        change liveReadBudget n D B (later.arena.memory.heap.length+2*D+1) ≤ _
        unfold liveReadBudget liveExecutionBudget
        dsimp only
        gcongr)
      let work := key.2+(AddressedLiveSampleStore.save arena key.1 frame rest).2+later.work+
        (AddressedLiveSampleLoad.load n later.arena key.1 rest).2+8
      refine ⟨⟨resumeSample score later.summary pending,final,work⟩,after,?_,?_,representedFinal,
        retained.trans unchanged,?_,?_,?_,?_⟩
      · simp only [storeLiveSamples,reached]
        change (AddressedLiveSampleStore.save arena key.1 frame rest).1.bind _ = _
        rw [stored,Option.bind_some,descended,Option.bind_some,loaded,Option.map_some]
        change some (⟨resumeSample score later.summary (wordSample (sampleWord pending)),final,work⟩ : StoredLiveSamples n) = _
        rw [wordSample_sampleWord]
      · rw [show later.summary = _ from summary]
        simp only [collectSummariesWithWork,collectWithCharges,reached]
        exact (observe_resume score k (collectSummariesWithWork score one k rest) pending).symm
      · change final.memory.heap.length ≤ arena.memory.heap.length+(k+1)*span
        rw [Nat.succ_mul]
        omega
      · change final.payloadTotal ≤ arena.payloadTotal+(k+1)*P
        rw [Nat.succ_mul,readWords]
        omega
      · dsimp only [work]
        rw [Nat.succ_mul]
        change _ ≤ k*liveSampleBudget n D B H W + (16*(D+1)^2+liveWriteBudget n D B H W+liveReadBudget n D B H+8)
        omega
      · intro query outside
        have earlier : BinaryArithmetic.value query < index+1 ∨
            index+1+k ≤ BinaryArithmetic.value query := by omega
        have different : BinaryArithmetic.value query ≠ BinaryArithmetic.value key.1 := by
          rw [keyValue]
          omega
        exact (untouched query earlier).trans (by rw [entries,ite_eq_right different])

def liveSampleStorageBudget {R : Type*} [Semiring R] (n count fees : R) : R :=
  let heap := 2*count+2+count*liveSampleSpan n count fees
  let words := count*AddressedSampleFrameCodec.payloadWidth n fees
  count*liveSampleBudget n count fees heap words+16*(count+1)^2+64*(2*count+2)^3+count+8

theorem liveSampleStorageBudget_mono {n n' count count' fees fees' : ℕ}
    (dimension : n ≤ n') (samples : count ≤ count') (width : fees ≤ fees') :
    liveSampleStorageBudget n count fees ≤ liveSampleStorageBudget n' count' fees' := by
  unfold liveSampleStorageBudget liveSampleSpan liveSampleBudget liveWriteBudget liveReadBudget liveExecutionBudget
    AddressedSampleFrameCodec.payloadWidth AddressedSampleFrameCodec.payloadBudget BinaryRawRational.budget
    BinaryRowFrameCodec.budget AddressedRowFrameWords.width
  dsimp only
  gcongr

open Polynomial in
theorem liveSampleStorageBudget_eval (n count fees : Polynomial ℕ) (x : ℕ) :
    (liveSampleStorageBudget n count fees).eval x = liveSampleStorageBudget (n.eval x) (count.eval x) (fees.eval x) := by
  simp [liveSampleStorageBudget,liveSampleSpan,liveSampleBudget,liveWriteBudget,liveReadBudget,liveExecutionBudget,
    AddressedSampleFrameCodec.payloadWidth,AddressedSampleFrameCodec.payloadBudget,BinaryRawRational.budget,
    BinaryRowFrameCodec.budget,AddressedRowFrameWords.width]

def runWithLiveSampleStorage {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let extent := DirectNaturalView.encode (extra+1)
  let arena := AddressedLiveSampleStore.start extent.1
  let initial := extent.2+arena.2+4
  match storeLiveSamples one score (extra+1) 0 arena.1 tape with
  | none => ((none,0),initial)
  | some saved =>
    let result := streamResult setup extra dispatch readback (closeSummaries saved.summary)
    (result.1,result.2+saved.work+initial)

set_option maxHeartbeats 1900000 in
theorem runWithLiveSampleStorage_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
      ∀ tape item, (one tape).1.1 = some item →
        item.1.2.size ≤ B ∧ (one tape).1.2.size ≤ B ∧ (one tape).2.size ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ liveSampleStorageBudget n (extra+1) B,
      runWithLiveSampleStorage D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let one := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let count := extra+1
  let extent := DirectNaturalView.encode count
  let arena := AddressedLiveSampleStore.start extent.1
  let logical : BinaryPayloadTrie.Store := ⟨extent.1,.empty⟩
  let heap := 2*count+2+count*liveSampleSpan n count B
  let words := count*AddressedSampleFrameCodec.payloadWidth n B
  have range : 0+count ≤ BinaryArithmetic.value logical.next := by
    simp only [logical,extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,
      BinaryArithmetic.value_bits,Nat.zero_add,le_rfl]
  have width : extent.1.length ≤ count := by
    simpa only [extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len]
      using BinaryNaturalOperations.size_le_self count
  have extentPaid : extent.2 ≤ 16*(count+1)^2 := by
    change (DirectNaturalView.encode count).2 ≤ _
    rw [DirectNaturalView.encode_eq]
    have fit := Nat.add_le_add_right (BinaryNaturalOperations.size_le_self count) 1
    exact (BinaryNaturalView.encode_paid count).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left fit 2))
  obtain ⟨represented,area,prepared⟩ := AddressedLiveSampleStore.start_spec extent.1
  have heapSize : arena.1.memory.heap.length+count*liveSampleSpan n count B ≤ heap := by
    change arena.1.memory.heap.length = 2*extent.1.length+2 at area
    rw [area]
    unfold heap
    omega
  have widthBound : arena.1.payloadTotal+count*AddressedSampleFrameCodec.payloadWidth n B ≤ words := by
    change 0+words ≤ words
    omega
  have prepLimit : arena.2 ≤ 64*(2*count+2)^3+count+4 := prepared.trans (by gcongr)
  obtain ⟨result,_,found,summary,_,_,_,_,paid,_⟩ := storeLiveSamples_spec (B:=B) (D:=count) one score fields
    count 0 arena.1 logical tape represented range (by simp) width heapSize widthBound
  let observed := observeSummaries count (collectSummariesWithWork score one count tape)
  let expected := streamResult setup extra dispatch readback (closeSummaries observed)
  have previous : runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape = expected := by
    let done := descendSamples one count tape []
    change streamResult setup extra dispatch readback (closeSummaries (done.2.foldl (resumeSample score) done.1)) = _
    rw [descend_samples_reference score one count tape []]
    rfl
  let extraWork := result.work+(extent.2+arena.2+4)
  refine ⟨extraWork,?_,?_⟩
  · change extraWork ≤ count*liveSampleBudget n count B heap words+16*(count+1)^2+64*(2*count+2)^3+count+8
    unfold extraWork
    omega
  · rw [previous,runWithLiveSampleStorage,found]
    let actual := streamResult setup extra dispatch readback (closeSummaries result.summary)
    have equal : actual = expected := congrArg
      (fun seen : StackedSummary (Output n) => streamResult setup extra dispatch readback (closeSummaries seen)) summary
    change (actual.1,actual.2+result.work+(extent.2+arena.2+4)) = _
    rw [equal]
    simp [extraWork,Nat.add_assoc]

theorem runWithLiveSampleStorage_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ liveSampleStorageBudget n (extra+1) B,
      runWithLiveSampleStorage D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) :=
  runWithLiveSampleStorage_refines D round draw extra confidence plan dispatch readback tape
    (addressedSampleFields_fit D round draw extra confidence plan dispatch readback accounted paid)

theorem runWithLiveSampleStorage_frames_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithAddressedSampleFrames D round draw extra confidence plan dispatch readback tape
    let actual := runWithLiveSampleStorage D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+liveSampleStorageBudget n (extra+1) B := by
  obtain ⟨oldFee,_,oldResult⟩ := runWithAddressedSampleFrames_refines_of_paid
    D round draw extra confidence plan dispatch readback tape accounted paid
  obtain ⟨newFee,payment,newResult⟩ := runWithLiveSampleStorage_refines_of_paid
    D round draw extra confidence plan dispatch readback tape accounted paid
  dsimp only
  rw [oldResult,newResult]
  exact ⟨rfl,by dsimp only; omega⟩

private abbrev ArenaSample (n : ℕ) := AddressedLiveSampleStore.Arena → Bits → Option (PaidVertexSampling.ArenaPlanResult n)

private def storeSharedSamples {n : ℕ} (one : ArenaSample n) (score : Output n → (Fraction × ℕ) × ℕ) :
    ℕ → ℕ → AddressedLiveSampleStore.Arena → Bits → Option (StoredLiveSamples n)
  | 0,_,arena,tape => some ⟨((some (none,tape),1),1),arena,0⟩
  | k+1,index,arena,tape => do
    let reached ← one arena tape
    let response := reached.result
    match response.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add response.1.2 4
      some ⟨((none,fee.1),fee.2+4+response.2),reached.arena,reached.transport⟩
    | some (first,rest) => do
      let key := DirectNaturalView.encode index
      let frame := sampleWord ⟨first,response.1.2,response.2⟩
      let written := AddressedLiveSampleStore.save reached.arena key.1 frame rest
      let initial := reached.transport+key.2+written.2+8
      let next ← written.1
      let later ← storeSharedSamples one score k (index+1) next rest
      let loaded := AddressedLiveSampleLoad.load n later.arena key.1 []
      let (saved,returned) ← loaded.1
      pure ⟨resumeSample score later.summary (wordSample saved),returned,initial+later.work+loaded.2⟩

set_option maxHeartbeats 3100000 in
private theorem storeSharedSamples_spec {n B D H W rowCells rowWords rowFee base : ℕ}
    (one : ArenaSample n) (reference : Bits → Read ((Output n × ℕ) × Bits) × ℕ)
    (score : Output n → (Fraction × ℕ) × ℕ) (extent : Bits)
    (fits : ∀ tape item, (reference tape).1.1 = some item →
      item.1.2.size ≤ B ∧ (reference tape).1.2.size ≤ B ∧ (reference tape).2.size ≤ B)
    (ready : ∀ (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits),
      arena.Represents logical → logical.next = extent →
      arena.memory.heap.length+rowCells ≤ H → arena.payloadTotal+rowWords ≤ W →
      ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
        one arena tape = some out ∧ out.result = reference tape ∧ out.arena.Represents returned ∧
        returned.next = extent ∧ Extends arena.memory.heap out.arena.memory.heap ∧
        out.arena.memory.heap.length ≤ arena.memory.heap.length+rowCells ∧
        out.arena.payloadTotal ≤ arena.payloadTotal+rowWords ∧ out.transport ≤ rowFee ∧
        ∀ query, value query < base →
          (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1)
    (baseRange : base ≤ value extent) (baseIndex : base ≤ D) (extentWidth : extent.length ≤ D)
    (k index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (represented : arena.Represents logical) (reserved : logical.next = extent) (range : index+k ≤ base)
    (heapRoom : arena.memory.heap.length+k*(rowCells+liveSampleSpan n D B) ≤ H)
    (wordRoom : arena.payloadTotal+k*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ≤ W) :
    let span := rowCells+liveSampleSpan n D B
    let width := rowWords+AddressedSampleFrameCodec.payloadWidth n B
    ∃ (result : StoredLiveSamples n) (returned : BinaryPayloadTrie.Store),
      storeSharedSamples one score k index arena tape = some result ∧
      result.summary = observeSummaries k (collectSummariesWithWork score reference k tape) ∧
      result.arena.Represents returned ∧ returned.next = extent ∧
      Extends arena.memory.heap result.arena.memory.heap ∧
      result.arena.memory.heap.length ≤ arena.memory.heap.length+k*span ∧
      result.arena.payloadTotal ≤ arena.payloadTotal+k*width ∧
      result.work ≤ k*(rowFee+liveSampleBudget n D B H W) ∧
      ∀ query, value query < base → (value query < index ∨ index+k ≤ value query) →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  induction k generalizing index arena logical tape with
  | zero => exact ⟨_,logical,rfl,rfl,represented,reserved,Extends.refl _,by simp,by simp,by simp,fun _ _ _ => rfl⟩
  | succ k ih =>
    let P := AddressedSampleFrameCodec.payloadWidth n B
    let span := rowCells+liveSampleSpan n D B
    let width := rowWords+P
    have spanEq : span = rowCells+(10*D+2*P+10) := rfl
    have widthEq : width = rowWords+P := rfl
    change arena.memory.heap.length+(k+1)*span ≤ H at heapRoom
    change arena.payloadTotal+(k+1)*width ≤ W at wordRoom
    rw [Nat.succ_mul] at heapRoom wordRoom
    obtain ⟨rows,rowStore,runRows,response,rowTracks,rowExtent,rowExtension,rowHeap,rowWord,rowPaid,rowUntouched⟩ :=
      ready arena logical tape represented reserved (by omega) (by omega)
    cases observed : (reference tape).1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add (reference tape).1.2 4
      refine ⟨⟨((none,fee.1),fee.2+4+(reference tape).2),rows.arena,rows.transport⟩,rowStore,?_,?_,
        rowTracks,rowExtent,rowExtension,?_,?_,?_,fun q inside _ => rowUntouched q inside⟩
      · simp only [storeSharedSamples,runRows,Bind.bind,Option.bind_some,response,observed,fee]
      · simp only [collectSummariesWithWork,collectWithCharges,observed,observeSummaries,Option.map_none,fee]
      · change rows.arena.memory.heap.length ≤ arena.memory.heap.length+(k+1)*span
        rw [Nat.succ_mul]
        omega
      · change rows.arena.payloadTotal ≤ arena.payloadTotal+(k+1)*width
        rw [Nat.succ_mul]
        omega
      · change rows.transport ≤ (k+1)*(rowFee+liveSampleBudget n D B H W)
        rw [Nat.succ_mul]
        omega
    | some item =>
      obtain ⟨first,rest⟩ := item
      let pending : PendingSample (Output n) := ⟨first,(reference tape).1.2,(reference tape).2⟩
      let frame := sampleWord pending
      let key := DirectNaturalView.encode index
      have keyValue : value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits]
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : value key.1 < value rowStore.next := by
        rw [keyValue,rowExtent]
        omega
      have allowed : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B :=
        fits tape (first,rest) observed
      obtain ⟨next,logicalNext,stored,tracks,agrees,writeExtension,writeSize,writeWords,savePaid⟩ :=
        AddressedLiveSampleStore.save_spec rowTracks key.1 frame rest keyRange (by rwa [rowExtent]) keyWidth allowed
      obtain ⟨updated,typedSaved,unchanged,_,entries⟩ :=
        AddressedSamplePayloadStore.save_spec rowStore key.1 frame keyRange (by rwa [rowExtent]) keyWidth allowed
      have equalStores : logicalNext = updated := Option.some.inj (agrees.symm.trans typedSaved)
      subst logicalNext
      change next.memory.heap.length ≤ rows.arena.memory.heap.length+2*D+2*P+3+6*D+6 at writeSize
      change next.payloadTotal ≤ rows.arena.payloadTotal+P at writeWords
      have nextHeap : next.memory.heap.length+k*span ≤ H := by omega
      have nextWords : next.payloadTotal+k*width ≤ W := by omega
      obtain ⟨later,after,descended,summary,representedAfter,retained,laterExtension,heapSize,wordsSize,laterPaid,untouched⟩ :=
        ih (index+1) next updated rest tracks (unchanged.trans rowExtent) (by omega) nextHeap nextWords
      have insideKey : value key.1 < base := by rw [keyValue]; omega
      have slot : (BinaryPayloadTrie.read after key.1).1 = some (AddressedSampleFrameCodec.writePayload frame).1 := by
        rw [untouched key.1 insideKey (Or.inl (by rw [keyValue]; omega)),entries,ite_eq_left rfl]
      obtain ⟨final,loaded,representedFinal,readExtension,readSize,readWords,loadPaid⟩ :=
        AddressedLiveSampleLoad.load_spec representedAfter key.1 frame [] keyWidth slot allowed
      change later.arena.memory.heap.length ≤ next.memory.heap.length+k*span at heapSize
      change later.arena.payloadTotal ≤ next.payloadTotal+k*width at wordsSize
      change final.memory.heap.length ≤ later.arena.memory.heap.length+2*D+1 at readSize
      have beforeWrite : rows.arena.memory.heap.length+2*D+2*P+3 ≤ H := by omega
      have beforeRead : later.arena.memory.heap.length+2*D+1 ≤ H := by omega
      have countedWords : rows.arena.payloadTotal+P ≤ W := by omega
      have saveLimit := savePaid.trans (show _ ≤ liveWriteBudget n D B H W from by
        change liveWriteBudget n D B (rows.arena.memory.heap.length+2*D+2*P+3) (rows.arena.payloadTotal+P) ≤ _
        unfold liveWriteBudget liveExecutionBudget BinaryRawRational.budget
        dsimp only
        gcongr)
      have loadLimit := loadPaid.trans (show _ ≤ liveReadBudget n D B H from by
        change liveReadBudget n D B (later.arena.memory.heap.length+2*D+1) ≤ _
        unfold liveReadBudget liveExecutionBudget
        dsimp only
        gcongr)
      let work := (rows.transport+key.2+(AddressedLiveSampleStore.save rows.arena key.1 frame rest).2+8)+
        later.work+(AddressedLiveSampleLoad.load n later.arena key.1 []).2
      refine ⟨⟨resumeSample score later.summary pending,final,work⟩,after,?_,?_,representedFinal,
        retained,rowExtension.trans (writeExtension.trans (laterExtension.trans readExtension)),?_,?_,?_,?_⟩
      · simp only [storeSharedSamples,runRows,Bind.bind,Option.bind_some,response,observed]
        change (AddressedLiveSampleStore.save rows.arena key.1 frame rest).1.bind _ = _
        rw [stored,Option.bind_some,descended,Option.bind_some,loaded,Option.bind_some]
        change some (⟨resumeSample score later.summary (wordSample (sampleWord pending)),final,work⟩ : StoredLiveSamples n) = _
        rw [wordSample_sampleWord]
      · rw [show later.summary = _ from summary]
        simp only [collectSummariesWithWork,collectWithCharges,observed]
        exact (observe_resume score k (collectSummariesWithWork score reference k rest) pending).symm
      · change final.memory.heap.length ≤ arena.memory.heap.length+(k+1)*span
        rw [Nat.succ_mul]
        omega
      · change final.payloadTotal ≤ arena.payloadTotal+(k+1)*width
        rw [Nat.succ_mul,readWords]
        omega
      · dsimp only [work]
        rw [Nat.succ_mul]
        change _ ≤ k*(rowFee+liveSampleBudget n D B H W)+
          (rowFee+(16*(D+1)^2+liveWriteBudget n D B H W+liveReadBudget n D B H+8))
        omega
      · intro query inside outside
        have earlier : value query < index+1 ∨ index+1+k ≤ value query := by omega
        have different : value query ≠ value key.1 := by rw [keyValue]; omega
        rw [untouched query inside earlier,entries,ite_eq_right different]
        exact rowUntouched query inside

private structure SharedDescent (n : ℕ) where
  stored : StoredLiveSamples n
  next : ℕ

private def descendSharedSamples {n : ℕ} (one : ArenaSample n) :
    ℕ → ℕ → AddressedLiveSampleStore.Arena → Bits → ℕ → Option (SharedDescent n)
  | 0,index,arena,tape,paid => some ⟨⟨((some (none,tape),1),1),arena,paid⟩,index⟩
  | k+1,index,arena,tape,paid => do
    let reached ← one arena tape
    let response := reached.result
    match response.1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add response.1.2 4
      some ⟨⟨((none,fee.1),fee.2+4+response.2),reached.arena,paid+reached.transport⟩,index⟩
    | some (first,rest) => do
      let key := DirectNaturalView.encode index
      let frame := sampleWord ⟨first,response.1.2,response.2⟩
      let written := AddressedLiveSampleStore.save reached.arena key.1 frame rest
      let next ← written.1
      descendSharedSamples one k (index+1) next rest (paid+(reached.transport+key.2+written.2+8))

private theorem descendSharedSamples_range {n : ℕ} (one : ArenaSample n)
    (k index : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (paid : ℕ)
    (done : SharedDescent n) (seen : descendSharedSamples one k index arena tape paid = some done) :
    index ≤ done.next ∧ done.next ≤ index+k := by
  induction k generalizing index arena tape paid with
  | zero =>
    simp only [descendSharedSamples,Option.some.injEq] at seen
    subst done
    exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    simp only [descendSharedSamples,Bind.bind] at seen
    cases called : one arena tape with
    | none => simp [called] at seen
    | some reached =>
      simp only [called,Option.bind_some] at seen
      cases response : reached.result.1.1 with
      | none =>
        simp only [response,Option.some.injEq] at seen
        subst done
        exact ⟨le_rfl,Nat.le_add_right _ _⟩
      | some answer =>
        obtain ⟨first,rest⟩ := answer
        simp only [response] at seen
        let key := DirectNaturalView.encode index
        let frame := sampleWord ⟨first,reached.result.1.2,reached.result.2⟩
        let written := AddressedLiveSampleStore.save reached.arena key.1 frame rest
        change written.1.bind _ = some done at seen
        cases saved : written.1 with
        | none => simp [saved] at seen
        | some next =>
          rw [saved,Option.bind_some] at seen
          obtain ⟨lower,upper⟩ := ih (index+1) next rest _ seen
          exact ⟨(Nat.le_succ index).trans lower,by omega⟩

private def sharedDescentBudget {R : Type*} [Semiring R] (n D B H W rowFee : R) : R :=
  rowFee+16*(D+1)^2+liveWriteBudget n D B H W+8

set_option maxHeartbeats 3700000 in
private theorem descendSharedFrames_spec {n B D H W rowCells rowWords rowFee base first : ℕ}
    (one : ArenaSample n) (reference : Bits → Read ((Output n × ℕ) × Bits) × ℕ)
    (extent : Bits)
    (fits : ∀ tape item, (reference tape).1.1 = some item →
      item.1.2.size ≤ B ∧ (reference tape).1.2.size ≤ B ∧ (reference tape).2.size ≤ B)
    (ready : ∀ (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits),
      arena.Represents logical → logical.next = extent →
      arena.memory.heap.length+rowCells ≤ H → arena.payloadTotal+rowWords ≤ W →
      ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
        one arena tape = some out ∧ out.result = reference tape ∧ out.arena.Represents returned ∧
        returned.next = extent ∧ Extends arena.memory.heap out.arena.memory.heap ∧
        out.arena.memory.heap.length ≤ arena.memory.heap.length+rowCells ∧
        out.arena.payloadTotal ≤ arena.payloadTotal+rowWords ∧ out.transport ≤ rowFee ∧
        ∀ query, value query < base →
          (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1)
    (baseRange : base ≤ value extent) (baseIndex : base ≤ D) (extentWidth : extent.length ≤ D)
    (k index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store)
    (tape : Bits) (paid : ℕ) (stack : List (PendingSample (Output n)))
    (represented : arena.Represents logical) (reserved : logical.next = extent) (range : index+k ≤ base)
    (aligned : index = first+stack.length)
    (savedFrames : ∀ j (atStack : j < stack.length),
      (BinaryPayloadTrie.read logical (first+(stack.length-1-j)).bits).1 =
        some (AddressedSampleFrameCodec.writePayload (sampleWord stack[j])).1)
    (heapRoom : arena.memory.heap.length+k*(rowCells+liveSampleSpan n D B) ≤ H)
    (wordRoom : arena.payloadTotal+k*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ≤ W) :
    let pending := descendSamples reference k tape stack
    ∃ (done : SharedDescent n) (store : BinaryPayloadTrie.Store),
      descendSharedSamples one k index arena tape paid = some done ∧
      done.next = first+pending.2.length ∧ done.stored.summary = pending.1 ∧
      done.stored.arena.Represents store ∧ store.next = extent ∧
      Extends arena.memory.heap done.stored.arena.memory.heap ∧
      done.stored.arena.memory.heap.length ≤ arena.memory.heap.length+k*(rowCells+liveSampleSpan n D B) ∧
      done.stored.arena.payloadTotal ≤ arena.payloadTotal+k*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ∧
      done.stored.work ≤ paid+k*sharedDescentBudget n D B H W rowFee ∧
      ∀ j (reached : j < pending.2.length),
        (BinaryPayloadTrie.read store (first+(pending.2.length-1-j)).bits).1 =
          some (AddressedSampleFrameCodec.writePayload (sampleWord pending.2[j])).1 := by
  induction k generalizing index arena logical tape paid stack with
  | zero =>
    exact ⟨_,logical,rfl,aligned,rfl,represented,reserved,Extends.refl _,by simp,by simp,by simp,savedFrames⟩
  | succ k ih =>
    let P := AddressedSampleFrameCodec.payloadWidth n B
    let span := rowCells+liveSampleSpan n D B
    let width := rowWords+P
    have spanEq : span = rowCells+(10*D+2*P+10) := rfl
    have widthEq : width = rowWords+P := rfl
    change arena.memory.heap.length+(k+1)*span ≤ H at heapRoom
    change arena.payloadTotal+(k+1)*width ≤ W at wordRoom
    rw [Nat.succ_mul] at heapRoom wordRoom
    obtain ⟨rows,rowsStore,runRows,response,rowTracks,rowExtent,rowExtension,rowHeap,rowWord,rowPaid,rowUntouched⟩ :=
      ready arena logical tape represented reserved (by omega) (by omega)
    cases observed : (reference tape).1.1 with
    | none =>
      let fee := BinaryNaturalOperations.add (reference tape).1.2 4
      let done : SharedDescent n :=
        ⟨⟨((none,fee.1),fee.2+4+(reference tape).2),rows.arena,paid+rows.transport⟩,index⟩
      refine ⟨done,rowsStore,?_,?_,?_,rowTracks,rowExtent,rowExtension,?_,?_,?_,?_⟩
      · simp only [descendSharedSamples,runRows,Bind.bind,Option.bind_some,response,observed,done,fee]
      · simpa only [descendSamples,observed,done] using aligned
      · simp only [descendSamples,observed,done,fee]
      · change rows.arena.memory.heap.length ≤ arena.memory.heap.length+(k+1)*span
        rw [Nat.succ_mul]
        omega
      · change rows.arena.payloadTotal ≤ arena.payloadTotal+(k+1)*width
        rw [Nat.succ_mul]
        omega
      · change paid+rows.transport ≤ paid+(k+1)*sharedDescentBudget n D B H W rowFee
        rw [Nat.succ_mul]
        unfold sharedDescentBudget
        omega
      · simp only [descendSamples,observed]
        intro j atStack
        have inside : value (first+(stack.length-1-j)).bits < base := by rw [value_bits]; omega
        rw [rowUntouched _ inside]
        exact savedFrames j atStack
    | some item =>
      obtain ⟨chosen,rest⟩ := item
      let pending : PendingSample (Output n) := ⟨chosen,(reference tape).1.2,(reference tape).2⟩
      let frame := sampleWord pending
      let key := DirectNaturalView.encode index
      have keyValue : value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits]
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : value key.1 < value rowsStore.next := by rw [keyValue,rowExtent]; omega
      have allowed : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B :=
        fits tape (chosen,rest) observed
      obtain ⟨next,logicalNext,stored,tracks,agrees,writeExtension,writeSize,writeWords,savePaid⟩ :=
        AddressedLiveSampleStore.save_spec rowTracks key.1 frame rest keyRange (by rwa [rowExtent]) keyWidth allowed
      obtain ⟨updated,typedSaved,keepsExtent,_,entries⟩ :=
        AddressedSamplePayloadStore.save_spec rowsStore key.1 frame keyRange (by rwa [rowExtent]) keyWidth allowed
      have equalStores : logicalNext = updated := Option.some.inj (agrees.symm.trans typedSaved)
      subst logicalNext
      change next.memory.heap.length ≤ rows.arena.memory.heap.length+2*D+2*P+3+6*D+6 at writeSize
      change next.payloadTotal ≤ rows.arena.payloadTotal+P at writeWords
      have nextHeap : next.memory.heap.length+k*span ≤ H := by omega
      have nextWords : next.payloadTotal+k*width ≤ W := by omega
      have enlarged : index+1 = first+(pending::stack).length := by simp only [List.length_cons]; omega
      have cached (j : ℕ) (withFrame : j < (pending::stack).length) :
          (BinaryPayloadTrie.read updated (first+((pending::stack).length-1-j)).bits).1 =
             some (AddressedSampleFrameCodec.writePayload (sampleWord (pending::stack)[j])).1 := by
        cases j with
        | zero =>
          have query : value (first+((pending::stack).length-1-0)).bits = value key.1 := by
            rw [value_bits,keyValue]
            simp only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,aligned]
          rw [entries,ite_eq_left query]
          rfl
        | succ j =>
          have prior : j < stack.length := by simpa using withFrame
          have term : first+((pending::stack).length-1-(j+1)) = first+(stack.length-1-j) := by
            simp only [List.length_cons]
            omega
          have other : value (first+((pending::stack).length-1-(j+1))).bits ≠ value key.1 := by
            rw [term,value_bits,keyValue]
            omega
          have earlier : value (first+(stack.length-1-j)).bits < base := by
            rw [value_bits]
            omega
          rw [entries,ite_eq_right other,term,rowUntouched _ earlier]
          exact savedFrames j prior
      let initial := rows.transport+key.2+(AddressedLiveSampleStore.save rows.arena key.1 frame rest).2+8
      obtain ⟨done,store,descended,count,summary,representedAfter,retained,laterExtension,heapSize,wordsSize,laterPaid,available⟩ :=
        ih (index+1) next updated rest (paid+initial) (pending::stack) tracks
          (keepsExtent.trans rowExtent) (by omega) enlarged cached nextHeap nextWords
      have beforeWrite : rows.arena.memory.heap.length+2*D+2*P+3 ≤ H := by omega
      have countedWords : rows.arena.payloadTotal+P ≤ W := by omega
      have saveLimit := savePaid.trans (show _ ≤ liveWriteBudget n D B H W from by
        change liveWriteBudget n D B (rows.arena.memory.heap.length+2*D+2*P+3) (rows.arena.payloadTotal+P) ≤ _
        unfold liveWriteBudget liveExecutionBudget BinaryRawRational.budget
        dsimp only
        gcongr)
      refine ⟨done,store,?_,?_,?_,representedAfter,retained,
        rowExtension.trans (writeExtension.trans laterExtension),?_,?_,?_,?_⟩
      · simp only [descendSharedSamples,runRows,Bind.bind,Option.bind_some,response,observed]
        change (AddressedLiveSampleStore.save rows.arena key.1 frame rest).1.bind _ = _
        rw [stored,Option.bind_some]
        exact descended
      · simpa only [descendSamples,observed,pending] using count
      · simpa only [descendSamples,observed,pending] using summary
      · change done.stored.arena.memory.heap.length ≤ next.memory.heap.length+k*span at heapSize
        change done.stored.arena.memory.heap.length ≤ arena.memory.heap.length+(k+1)*span
        rw [Nat.succ_mul]
        omega
      · change done.stored.arena.payloadTotal ≤ next.payloadTotal+k*width at wordsSize
        change done.stored.arena.payloadTotal ≤ arena.payloadTotal+(k+1)*width
        rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul]
        dsimp only [initial,sharedDescentBudget] at laterPaid ⊢
        omega
      · simpa only [descendSamples,observed,pending] using available

private abbrev SampleFrameRestore (n : ℕ) :=
  (StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n)) →
    ℕ → Bits → AddressedLiveSampleStore.Arena → StackedSummary (Output n) → ℕ →
      Read (StackedSummary (Output n) × AddressedLiveSampleStore.Arena)

private def restoreStreamedSampleFrames {n : ℕ} : SampleFrameRestore n :=
  fun step count cursor arena seed paid =>
    if count = 0 then (some (seed,arena),paid)
    else
      let saved := AddressedSavedFrameStream.readFrames n arena cursor []
      (saved.1.map fun (frames,next) => (frames.foldl step seed,next),paid+saved.2+4*count+4)

private def SampleRestoreContract {n : ℕ} (restore : SampleFrameRestore n)
    (D H W B readSpan readFee : ℕ) : Prop :=
  ∀ (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n))
      (cursor : Bits) (initial : StackedSummary (Output n)) (paid : ℕ)
      (expected : List (AddressedSampleFrameCodec.Frame n))
      (arena : AddressedLiveSampleStore.Arena) (store : BinaryPayloadTrie.Store),
    arena.Represents store → Normal cursor → value cursor = expected.length → cursor.length ≤ D → expected.length ≤ D →
    arena.memory.heap.length+expected.length*readSpan ≤ H → arena.payloadTotal ≤ W →
    (∀ j (inside : j < expected.length),
      (BinaryPayloadTrie.read store (value []+(expected.length-1-j)).bits).1 =
        some (AddressedSampleFrameCodec.writePayload expected[j]).1) →
    (∀ frame ∈ expected, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) →
    let actual := restore step expected.length cursor arena initial paid
    ∃ next : AddressedLiveSampleStore.Arena, actual.1 = some (expected.foldl step initial,next) ∧
      next.Represents store ∧ Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      next.memory.heap.length ≤ arena.memory.heap.length+expected.length*readSpan ∧
      actual.2 ≤ paid+expected.length*readFee

private def storeSharedSamplesUsing {n : ℕ} (restore : SampleFrameRestore n) (one : ArenaSample n)
    (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n)) (k : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Option (StoredLiveSamples n) := do
  let done ← descendSharedSamples one k 0 arena tape 0
  let cursor := DirectNaturalView.encode done.next
  let resumed := restore step
    done.next cursor.1 done.stored.arena done.stored.summary (done.stored.work+cursor.2)
  let (summary,returned) ← resumed.1
  pure ⟨summary,returned,resumed.2⟩

private def storeSharedSamplesBy {n : ℕ} (restore : SampleFrameRestore n) (one : ArenaSample n)
    (score : Output n → (Fraction × ℕ) × ℕ) (k : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Option (StoredLiveSamples n) :=
  storeSharedSamplesUsing restore one (fun summary frame => resumeSample score summary (wordSample frame)) k arena tape

set_option maxHeartbeats 3700000 in
private theorem storeSharedSamplesUsing_spec {n B D H W rowCells rowWords rowFee base : ℕ}
    (restore : SampleFrameRestore n) (readSpan readFee : ℕ)
    (valid : SampleRestoreContract restore D H W B readSpan readFee)
    (one : ArenaSample n) (reference : Bits → Read ((Output n × ℕ) × Bits) × ℕ)
    (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n)) (extent : Bits)
    (fits : ∀ tape item, (reference tape).1.1 = some item →
      item.1.2.size ≤ B ∧ (reference tape).1.2.size ≤ B ∧ (reference tape).2.size ≤ B)
    (ready : ∀ (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits),
      arena.Represents logical → logical.next = extent →
      arena.memory.heap.length+rowCells ≤ H → arena.payloadTotal+rowWords ≤ W →
      ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
        one arena tape = some out ∧ out.result = reference tape ∧ out.arena.Represents returned ∧
        returned.next = extent ∧ Extends arena.memory.heap out.arena.memory.heap ∧
        out.arena.memory.heap.length ≤ arena.memory.heap.length+rowCells ∧
        out.arena.payloadTotal ≤ arena.payloadTotal+rowWords ∧ out.transport ≤ rowFee ∧
        ∀ query, value query < base →
          (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1)
    (baseRange : base ≤ value extent) (baseIndex : base ≤ D) (extentWidth : extent.length ≤ D)
    (k : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (represented : arena.Represents logical) (reserved : logical.next = extent) (range : k ≤ base)
    (heapRoom : arena.memory.heap.length+k*(rowCells+liveSampleSpan n D B+readSpan) ≤ H)
    (wordRoom : arena.payloadTotal+k*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ≤ W) :
    let pending := descendSamples reference k tape []
    ∃ (result : StoredLiveSamples n) (returned : BinaryPayloadTrie.Store),
      storeSharedSamplesUsing restore one step k arena tape = some result ∧
      result.summary = (pending.2.map sampleWord).foldl step pending.1 ∧
      result.arena.Represents returned ∧ returned.next = extent ∧
      Extends arena.memory.heap result.arena.memory.heap ∧ result.arena.memory.heap.length ≤ H ∧
      result.arena.payloadTotal ≤ W ∧
      result.work ≤ k*(sharedDescentBudget n D B H W rowFee+
        readFee)+16*(D+1)^2 := by
  let span := rowCells+liveSampleSpan n D B
  have writeRoom : arena.memory.heap.length+k*span ≤ H := by
    change arena.memory.heap.length+k*(span+readSpan) ≤ H at heapRoom
    rw [Nat.mul_add] at heapRoom
    omega
  obtain ⟨done,store,descended,count,initialSummary,tracks,extentEq,ext,growth,payload,paid,available⟩ :=
    descendSharedFrames_spec (first := 0) one reference extent fits ready baseRange baseIndex extentWidth
      k 0 arena logical tape 0 [] represented reserved (by simpa using range) rfl
      (by simp) writeRoom wordRoom
  let pending := descendSamples reference k tape []
  let frames := pending.2.map sampleWord
  let cursor := DirectNaturalView.encode done.next
  have steps : frames.length ≤ k := by
    simpa only [frames,List.length_map,pending,List.length_nil,Nat.zero_add] using
      descend_sample_count reference k tape ([] : List (PendingSample (Output n)))
  have exactCount : done.next = frames.length := by
    simpa only [frames,List.length_map,pending,Nat.zero_add] using count
  have cursorCount : value cursor.1 = frames.length := by
    simp only [cursor,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits,exactCount]
  have cursorCanonical : Normal cursor.1 := by
    simp only [cursor,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits]
    have normal := (trim_spec done.next.bits).1
    have canonical := normal_bits normal
    rw [(trim_spec done.next.bits).2.1,value_bits] at canonical
    rwa [← canonical] at normal
  have cursorWidth : cursor.1.length ≤ D := by
    have room := (exactCount.le.trans steps).trans (range.trans baseIndex)
    have width := (BinaryNaturalOperations.size_le_self done.next).trans room
    simpa only [cursor,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using width
  have cursorPaid : cursor.2 ≤ 16*(D+1)^2 := by
    have room := (exactCount.le.trans steps).trans (range.trans baseIndex)
    have width := (BinaryNaturalOperations.size_le_self done.next).trans room
    change (DirectNaturalView.encode done.next).2 ≤ _
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid done.next).trans (by gcongr)
  have readRoom : done.stored.arena.memory.heap.length+frames.length*readSpan ≤ H := by
    change arena.memory.heap.length+k*(span+readSpan) ≤ H at heapRoom
    rw [Nat.mul_add] at heapRoom
    have fewer := Nat.mul_le_mul_right readSpan steps
    change done.stored.arena.memory.heap.length ≤ arena.memory.heap.length+k*span at growth
    omega
  have remainingWords := payload.trans wordRoom
  have installed (j : ℕ) (reached : j < frames.length) :
      (BinaryPayloadTrie.read store (value []+(frames.length-1-j)).bits).1 =
        some (AddressedSampleFrameCodec.writePayload frames[j]).1 := by
    have earlier : j < pending.2.length := by simpa only [frames,List.length_map] using reached
    simpa only [value,frames,List.length_map,List.getElem_map,pending,Nat.zero_add] using available j earlier
  have fields : ∀ frame ∈ frames, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B := by
    intro frame member
    obtain ⟨raw,listMember,rfl⟩ := List.mem_map.mp member
    exact descend_sample_width reference k fits tape [] (by simp) raw listMember
  let folded := restore step frames.length cursor.1
    done.stored.arena done.stored.summary (done.stored.work+cursor.2)
  obtain ⟨out,readResult,representedOut,readExtension,sameWords,size,readPaid⟩ :=
    valid step cursor.1 done.stored.summary (done.stored.work+cursor.2) frames done.stored.arena store
      tracks cursorCanonical cursorCount cursorWidth (steps.trans (range.trans baseIndex))
      readRoom remainingWords installed fields
  let result : StoredLiveSamples n := ⟨frames.foldl step done.stored.summary,out,folded.2⟩
  let resumedBefore := restore step done.next cursor.1
    done.stored.arena done.stored.summary (done.stored.work+cursor.2)
  have resumed : resumedBefore = folded :=
    congrArg (fun k => restore step k cursor.1 done.stored.arena
      done.stored.summary (done.stored.work+cursor.2)) exactCount
  refine ⟨result,store,?_,?_,representedOut,extentEq,ext.trans readExtension,size.trans readRoom,?_,?_⟩
  · simp only [storeSharedSamplesUsing,descended,Bind.bind,Option.bind_some]
    change (resumedBefore.1.bind (fun answer => some (⟨answer.1,answer.2,resumedBefore.2⟩ : StoredLiveSamples n))) =
      some result
    rw [resumed]
    have loaded : folded.1 = some (frames.foldl step done.stored.summary,out) := readResult
    simp only [loaded,Option.bind_some,result]
  · change frames.foldl step done.stored.summary = frames.foldl step pending.1
    change done.stored.summary = pending.1 at initialSummary
    rw [initialSummary]
  · change out.payloadTotal ≤ W
    rwa [sameWords]
  · change folded.2 ≤ _
    change folded.2 ≤ done.stored.work+cursor.2+
      frames.length*readFee at readPaid
    have readBound := Nat.mul_le_mul_right (readFee) steps
    rw [Nat.mul_add]
    omega

private def addStoredWork {n : ℕ} (paid : ℕ) (state : StoredLiveSamples n) : StoredLiveSamples n :=
  {state with work := paid+state.work}

private def reloadSharedSampleAt {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (key : Bits) (state : StoredLiveSamples n) : Option (StoredLiveSamples n) :=
  let loaded := AddressedLiveSampleLoad.load n state.arena key []
  loaded.1.map fun (saved,returned) =>
    ⟨resumeSample score state.summary (wordSample saved),returned,state.work+loaded.2⟩

private def reloadSharedSample {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (index : ℕ) (state : StoredLiveSamples n) : Option (StoredLiveSamples n) :=
  reloadSharedSampleAt score index.bits state

private theorem reloadSharedSample_addWork {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (index paid : ℕ) (state : StoredLiveSamples n) :
    reloadSharedSample score index (addStoredWork paid state) =
      (reloadSharedSample score index state).map (addStoredWork paid) := by
  simp only [reloadSharedSample,reloadSharedSampleAt,addStoredWork,Option.map_map,Function.comp_def,Nat.add_assoc]

private def restoreSharedSamples {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (first : ℕ) : ℕ → StoredLiveSamples n → Option (StoredLiveSamples n)
  | 0,state => some state
  | k+1,state => (reloadSharedSample score (first+k) state).bind (restoreSharedSamples score first k)

private theorem restoreSharedSamples_first {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (k first : ℕ) (state : StoredLiveSamples n) :
    restoreSharedSamples score first (k+1) state =
      (restoreSharedSamples score (first+1) k state).bind (reloadSharedSample score first) := by
  induction k generalizing state with
  | zero =>
    cases loaded : reloadSharedSample score first state <;> simp [restoreSharedSamples,loaded]
  | succ k ih =>
    have address : first+(k+1) = (first+1)+k := by omega
    change (reloadSharedSample score (first+(k+1)) state).bind (restoreSharedSamples score first (k+1)) =
      ((reloadSharedSample score ((first+1)+k) state).bind (restoreSharedSamples score (first+1) k)).bind
        (reloadSharedSample score first)
    rw [address,Option.bind_assoc]
    apply congrArg (fun step => (reloadSharedSample score ((first+1)+k) state).bind step)
    funext next
    exact ih next

set_option maxHeartbeats 2000000 in
private theorem descendAndRestoreSharedSamples_eq {n : ℕ} (one : ArenaSample n)
    (score : Output n → (Fraction × ℕ) × ℕ) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (paid : ℕ) :
    (descendSharedSamples one k index arena tape paid).bind
      (fun done => restoreSharedSamples score index (done.next-index) done.stored) =
      (storeSharedSamples one score k index arena tape).map (addStoredWork paid) := by
  induction k generalizing index arena tape paid with
  | zero => simp [descendSharedSamples,restoreSharedSamples,storeSharedSamples,addStoredWork]
  | succ k ih =>
    cases called : one arena tape with
    | none => simp [descendSharedSamples,storeSharedSamples,called]
    | some reached =>
      cases response : reached.result.1.1 with
      | none =>
        simp [descendSharedSamples,restoreSharedSamples,storeSharedSamples,called,response,addStoredWork]
      | some answer =>
        obtain ⟨first,rest⟩ := answer
        let key := DirectNaturalView.encode index
        let frame := sampleWord ⟨first,reached.result.1.2,reached.result.2⟩
        let written := AddressedLiveSampleStore.save reached.arena key.1 frame rest
        let initial := reached.transport+key.2+written.2+8
        cases writtenStep : written.1 with
        | none =>
          simp only [descendSharedSamples,storeSharedSamples,called,Bind.bind,Option.bind_some,response]
          change (written.1.bind _).bind _ = (written.1.bind _).map _
          simp only [writtenStep,Option.bind_none,Option.map_none]
        | some next =>
          have descended : descendSharedSamples one (k+1) index arena tape paid =
              descendSharedSamples one k (index+1) next rest (paid+initial) := by
            simp only [descendSharedSamples,called,Bind.bind,Option.bind_some,response]
            change written.1.bind _ = _
            rw [writtenStep,Option.bind_some]
          have keyBits : key.1 = index.bits := by
            simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits]
          have writeCost : initial =
              reached.transport+(DirectNaturalView.encode index).2+
                (AddressedLiveSampleStore.save reached.arena index.bits frame rest).2+8 := by
            unfold initial written
            rw [keyBits]
          have stored : storeSharedSamples one score (k+1) index arena tape =
              (storeSharedSamples one score k (index+1) next rest).bind
                (fun tail => (reloadSharedSample score index tail).map (addStoredWork initial)) := by
            simp only [storeSharedSamples,called,Bind.bind,Option.bind_some,response]
            change written.1.bind _ = _
            rw [writtenStep,Option.bind_some]
            apply congrArg ((storeSharedSamples one score k (index+1) next rest).bind)
            funext tail
            unfold reloadSharedSample reloadSharedSampleAt
            change (AddressedLiveSampleLoad.load n tail.arena key.1 []).1.bind _ = _
            rw [keyBits]
            cases loaded : (AddressedLiveSampleLoad.load n tail.arena index.bits []).1 with
            | none => simp [loaded]
            | some data =>
              obtain ⟨saved,returned⟩ := data
              simp [addStoredWork,writeCost,Nat.add_assoc,loaded,frame]
          rw [descended,stored]
          let result := descendSharedSamples one k (index+1) next rest (paid+initial)
          have tail := ih (index+1) next rest (paid+initial)
          change result.bind _ = _ at tail
          change result.bind _ = _
          cases doneStep : result with
          | none =>
            simp only [doneStep,Option.bind_none] at tail ⊢
            have absent : storeSharedSamples one score k (index+1) next rest = none := by
              cases returned : storeSharedSamples one score k (index+1) next rest with
              | none => rfl
              | some _ => simp [returned] at tail
            rw [absent,Option.bind_none,Option.map_none]
          | some done =>
            have earlier : index+1 ≤ done.next := (descendSharedSamples_range one k (index+1) next rest
              (paid+initial) done doneStep).1
            have count : done.next-index = (done.next-(index+1))+1 := by omega
            simp only [doneStep,Option.bind_some] at tail ⊢
            rw [count,restoreSharedSamples_first,tail]
            cases storeSharedSamples one score k (index+1) next rest with
            | none => rfl
            | some saved =>
              change reloadSharedSample score index (addStoredWork (paid+initial) saved) =
                ((reloadSharedSample score index saved).map (addStoredWork initial)).map (addStoredWork paid)
              rw [reloadSharedSample_addWork,Option.map_map]
              congr 1
              funext state
              simp [addStoredWork,Nat.add_assoc]

private def storeSharedSamplesTail {n : ℕ} (one : ArenaSample n)
    (score : Output n → (Fraction × ℕ) × ℕ) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Option (StoredLiveSamples n) :=
  (descendSharedSamples one k index arena tape 0).bind
    (fun done => restoreSharedSamples score index (done.next-index) done.stored)

@[csimp] private theorem storeSharedSamples_compiler_eq : @storeSharedSamples = @storeSharedSamplesTail := by
  funext n one score k index arena tape
  rw [storeSharedSamplesTail,descendAndRestoreSharedSamples_eq]
  cases storeSharedSamples one score k index arena tape <;> simp [addStoredWork]

def sampleReadbackBudget {R : Type*} [Semiring R] (slots : R) : R :=
  BinaryRawRational.budget (slots+1)+16*(slots+1)^2+8

theorem sampleReadbackBudget_mono {a b : ℕ} (bound : a ≤ b) :
    sampleReadbackBudget a ≤ sampleReadbackBudget b := by
  unfold sampleReadbackBudget BinaryRawRational.budget
  gcongr

open Polynomial in
theorem sampleReadbackBudget_eval (slots : Polynomial ℕ) (x : ℕ) :
    (sampleReadbackBudget slots).eval x = sampleReadbackBudget (slots.eval x) := by
  simp [sampleReadbackBudget,BinaryRawRational.budget]

private def sampleReadbackAddress (first offset : ℕ) : Bits × ℕ :=
  let address := BinaryNaturalOperations.add first offset
  let key := DirectNaturalView.encode address.1
  (key.1,address.2+key.2+4)

set_option maxHeartbeats 1500000 in
private theorem sampleReadbackAddress_spec {first offset slots : ℕ} (fits : first+offset ≤ slots) :
    (sampleReadbackAddress first offset).1 = (first+offset).bits ∧
      (sampleReadbackAddress first offset).2 ≤ sampleReadbackBudget slots := by
  let address := BinaryNaturalOperations.add first offset
  let key := DirectNaturalView.encode address.1
  have addressValue : address.1 = first+offset := BinaryNaturalOperations.add_value _ _
  have firstFit : first ≤ slots+1 := (Nat.le_add_right first offset).trans (Nat.le_succ_of_le fits)
  have offsetFit : offset ≤ slots+1 := (Nat.le_add_left offset first).trans (Nat.le_succ_of_le fits)
  have addressPaid : address.2 ≤ BinaryRawRational.budget (slots+1)+4 :=
    BinaryNaturalOperations.add_paid
      ((BinaryNaturalOperations.size_le_self first).trans firstFit)
      ((BinaryNaturalOperations.size_le_self offset).trans offsetFit)
  have keyBits : key.1 = (first+offset).bits := by
    simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,addressValue]
  have keyPaid : key.2 ≤ 16*(slots+1)^2 := by
    simp only [key,DirectNaturalView.encode_eq,addressValue]
    have width := (BinaryNaturalOperations.size_le_self (first+offset)).trans fits
    exact (BinaryNaturalView.encode_paid (first+offset)).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2))
  refine ⟨keyBits,?_⟩
  change address.2+key.2+4 ≤ sampleReadbackBudget slots
  calc
    _ ≤ (BinaryRawRational.budget (slots+1)+4)+16*(slots+1)^2+4 :=
      Nat.add_le_add_right (Nat.add_le_add addressPaid keyPaid) 4
    _ = sampleReadbackBudget slots := by unfold sampleReadbackBudget; omega

private def restoreSharedSamplesWithWork {n : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (first : ℕ) : ℕ → StoredLiveSamples n → ℕ → Read (StoredLiveSamples n)
  | 0,state,paid => (some state,paid)
  | k+1,state,paid =>
    let key := sampleReadbackAddress first k
    let work := paid+key.2
    match reloadSharedSampleAt score key.1 state with
    | none => (none,work)
    | some returned => restoreSharedSamplesWithWork score first k returned work

set_option maxHeartbeats 1500000 in
private theorem restoreSharedSamplesWithWork_spec {n D : ℕ} (score : Output n → (Fraction × ℕ) × ℕ)
    (first k : ℕ) (state : StoredLiveSamples n) (paid : ℕ) (fits : first+k ≤ D) :
    let reached := restoreSharedSamplesWithWork score first k state paid
    reached.1 = restoreSharedSamples score first k state ∧ reached.2 ≤ paid+k*sampleReadbackBudget D := by
  induction k generalizing state paid with
  | zero =>
    exact ⟨rfl,by simp only [restoreSharedSamplesWithWork,Nat.zero_mul,Nat.add_zero,le_rfl]⟩
  | succ k ih =>
    have room : first+k ≤ D := by omega
    obtain ⟨keyBits,keyPaid⟩ := sampleReadbackAddress_spec room
    let work := paid+(sampleReadbackAddress first k).2
    have workBound : work ≤ paid+sampleReadbackBudget D := Nat.add_le_add_left keyPaid paid
    have sameRead : reloadSharedSampleAt score (sampleReadbackAddress first k).1 state =
        reloadSharedSample score (first+k) state :=
      congrArg (fun bits => reloadSharedSampleAt score bits state) keyBits
    simp only [restoreSharedSamplesWithWork,restoreSharedSamples,sameRead]
    cases reloadSharedSample score (first+k) state with
    | none =>
      refine ⟨rfl,?_⟩
      change work ≤ paid+(k+1)*sampleReadbackBudget D
      rw [Nat.succ_mul]
      omega
    | some next =>
      obtain ⟨result,paidNext⟩ := ih next work room
      refine ⟨result,paidNext.trans ?_⟩
      rw [Nat.succ_mul]
      omega

private def storeSharedSamplesWithReadbackWork {n : ℕ} (one : ArenaSample n)
    (score : Output n → (Fraction × ℕ) × ℕ) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Read (StoredLiveSamples n) :=
  match descendSharedSamples one k index arena tape 0 with
  | none => (none,0)
  | some done => restoreSharedSamplesWithWork score index (done.next-index) done.stored 0

private theorem storeSharedSamplesWithReadbackWork_spec {n D : ℕ} (one : ArenaSample n)
    (score : Output n → (Fraction × ℕ) × ℕ) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (room : index+k ≤ D) :
    let reached := storeSharedSamplesWithReadbackWork one score k index arena tape
    reached.1 = storeSharedSamples one score k index arena tape ∧ reached.2 ≤ k*sampleReadbackBudget D := by
  rw [storeSharedSamples_compiler_eq]
  unfold storeSharedSamplesWithReadbackWork storeSharedSamplesTail
  cases seen : descendSharedSamples one k index arena tape 0 with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some done =>
    obtain ⟨lower,upper⟩ := descendSharedSamples_range one k index arena tape 0 done seen
    have keys : index+(done.next-index) ≤ D := by omega
    have count : done.next-index ≤ k := by omega
    obtain ⟨result,paid⟩ := restoreSharedSamplesWithWork_spec score index (done.next-index) done.stored 0 keys
    have bounded : (restoreSharedSamplesWithWork score index (done.next-index) done.stored 0).2 ≤
        (done.next-index)*sampleReadbackBudget D := by
      simpa only [Nat.zero_add] using paid
    exact ⟨result,bounded.trans (Nat.mul_le_mul_right _ count)⟩

private structure SharedLiveSetup where
  samples : ℕ
  arena : AddressedLiveSampleStore.Arena
  work : ℕ

private def prepareSharedStorage {n : ℕ} (plan : PhysicalCoverReader.Plan n) (extra : ℕ) : SharedLiveSetup :=
  let counted := PaidVertexSampling.rowsCountWithWork plan
  let samples := BinaryNaturalOperations.add extra 1
  let capacity := BinaryNaturalOperations.add samples.1 counted.1
  let extent := DirectNaturalView.encode capacity.1
  let initialized := AddressedLiveSampleStore.start extent.1
  ⟨samples.1,initialized.1,counted.2+samples.2+capacity.2+extent.2+initialized.2+8⟩

private def sharedStorageSetupBudget {R : Type*} [Semiring R] (rows slots : R) : R :=
  (rows*(BinaryRawRational.budget (slots+1)+8)+1)+2*(BinaryRawRational.budget (slots+1)+4)+
    16*(slots+1)^2+64*(2*slots+2)^3+slots+12

set_option maxHeartbeats 2200000 in
private theorem prepareSharedStorage_spec {n : ℕ} (plan : PhysicalCoverReader.Plan n) (extra : ℕ) :
    let rows := ChargedPhysicalVertexSolver.rowsCount plan
    let slots := extra+1+rows
    let prepared := prepareSharedStorage plan extra
    ∃ extent : Bits, prepared.samples = extra+1 ∧ value extent = slots ∧ extent.length ≤ slots ∧
      prepared.arena.Represents ⟨extent,.empty⟩ ∧ prepared.arena.memory.heap.length ≤ 2*slots+2 ∧
      prepared.arena.payloadTotal = 0 ∧ prepared.work ≤ sharedStorageSetupBudget rows slots := by
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  let count := extra+1
  let slots := count+rows
  let counted := PaidVertexSampling.rowsCountWithWork plan
  let samples := BinaryNaturalOperations.add extra 1
  let capacity := BinaryNaturalOperations.add samples.1 counted.1
  let extent := DirectNaturalView.encode capacity.1
  let initialized := AddressedLiveSampleStore.start extent.1
  have countFits : count ≤ slots := Nat.le_add_right _ _
  have rowsFit : rows ≤ slots := Nat.le_add_left _ _
  obtain ⟨rowsValue,rowsPaid⟩ := PaidVertexSampling.rowsCountWithWork_spec plan rowsFit
  have sampleValue : samples.1 = count := BinaryNaturalOperations.add_value _ _
  have capacityValue : capacity.1 = slots := by
    simp only [capacity,BinaryNaturalOperations.add_value,sampleValue,counted,rowsValue,slots,rows]
  have extentValue : value extent.1 = slots := by
    simp only [extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits,capacityValue]
  have extentWidth : extent.1.length ≤ slots := by
    simpa only [extent,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len,capacityValue]
      using BinaryNaturalOperations.size_le_self slots
  have extentPaid : extent.2 ≤ 16*(slots+1)^2 := by
    simp only [extent,DirectNaturalView.encode_eq,capacityValue]
    exact (BinaryNaturalView.encode_paid slots).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right (BinaryNaturalOperations.size_le_self slots) 1) 2))
  have samplePaid : samples.2 ≤ BinaryRawRational.budget (slots+1)+4 := by
    apply BinaryNaturalOperations.add_paid
    · exact (BinaryNaturalOperations.size_le_self extra).trans (by dsimp only [slots,count]; omega)
    · simp
  have capacityPaid : capacity.2 ≤ BinaryRawRational.budget (slots+1)+4 := by
    apply BinaryNaturalOperations.add_paid
    · rw [sampleValue]
      exact (BinaryNaturalOperations.size_le_self count).trans (Nat.le_succ_of_le countFits)
    · rw [show counted.1 = rows from rowsValue]
      exact (BinaryNaturalOperations.size_le_self rows).trans (Nat.le_succ_of_le rowsFit)
  obtain ⟨represented,heapSize,initializedPaid⟩ := AddressedLiveSampleStore.start_spec extent.1
  have initBound : initialized.2 ≤ 64*(2*slots+2)^3+slots+4 := initializedPaid.trans (by gcongr)
  refine ⟨extent.1,sampleValue,extentValue,extentWidth,represented,?_,rfl,?_⟩
  · change initialized.1.memory.heap.length ≤ 2*slots+2
    rw [show initialized.1.memory.heap.length = 2*extent.1.length+2 from heapSize]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 extentWidth) 2
  · have rowCharge : counted.2 ≤ rows*(BinaryRawRational.budget (slots+1)+8)+1 := rowsPaid
    change counted.2+samples.2+capacity.2+extent.2+initialized.2+8 ≤ sharedStorageSetupBudget rows slots
    unfold sharedStorageSetupBudget
    omega

private def finishSharedStorage {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback initial : ℕ) : Option (StoredLiveSamples n) → Read (Result n) × ℕ
  | none => ((none,0),initial)
  | some saved =>
    let result := streamResult setup extra dispatch readback (closeSummaries saved.summary)
    (result.1,result.2+saved.work+initial)

/-- Samples occupy the first keys. The reached rows reuse a disjoint
interval in the same addressed heap during every sample. -/
def runWithSharedLiveStorage {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  finishSharedStorage setup extra dispatch readback prepared.work
    (storeSharedSamples one score prepared.samples 0 prepared.arena tape)

/-- Account for reconstructing each sample address during reverse readback. -/
def runWithChargedSampleReadback {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  let reached := storeSharedSamplesWithReadbackWork one score prepared.samples 0 prepared.arena tape
  let result := finishSharedStorage setup extra dispatch readback prepared.work reached.1
  (result.1,result.2+reached.2)

theorem runWithChargedSampleReadback_refines {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) :
    let prior := runWithSharedLiveStorage D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ (extra+1)*sampleReadbackBudget (extra+1),
      runWithChargedSampleReadback D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  let reached := storeSharedSamplesWithReadbackWork one score prepared.samples 0 prepared.arena tape
  obtain ⟨_,measured,_⟩ := prepareSharedStorage_spec plan extra
  have sampleCount : prepared.samples = extra+1 := measured
  have room : 0+prepared.samples ≤ extra+1 := by rw [Nat.zero_add,sampleCount]
  obtain ⟨exactRead,paid⟩ := storeSharedSamplesWithReadbackWork_spec one score prepared.samples 0 prepared.arena tape room
  let finish := finishSharedStorage setup extra dispatch readback prepared.work
  refine ⟨reached.2,?_,?_⟩
  · have bound : reached.2 ≤ prepared.samples*sampleReadbackBudget (extra+1) := paid
    rwa [sampleCount] at bound
  · have exactResult : finish reached.1 =
        runWithSharedLiveStorage D round draw extra confidence plan dispatch readback tape :=
      congrArg finish exactRead
    change ((finish reached.1).1,(finish reached.1).2+reached.2) = _
    rw [exactResult]

def sharedLiveStorageBudget {R : Type*} [Semiring R] (n rows samples fees : R) : R :=
  let slots := samples+rows
  let heap := 2*slots+2+samples*(rows*PaidVertexSampling.liveRowSpan n slots fees+liveSampleSpan n slots fees)
  let words := samples*(rows*AddressedRowFrameWords.width n fees+AddressedSampleFrameCodec.payloadWidth n fees)
  samples*(rows*PaidVertexSampling.liveRowBudget n slots fees heap words+liveSampleBudget n slots fees heap words)+
    sharedStorageSetupBudget rows slots

set_option maxHeartbeats 2500000 in
theorem runWithSharedLiveStorage_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    let prior := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ sharedLiveStorageBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B,
      runWithSharedLiveStorage D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  let count := extra+1
  let slots := count+rows
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  let rowCells := rows*PaidVertexSampling.liveRowSpan n slots B
  let rowWords := rows*AddressedRowFrameWords.width n B
  let H := 2*slots+2+count*(rowCells+liveSampleSpan n slots B)
  let W := count*(rowWords+AddressedSampleFrameCodec.payloadWidth n B)
  let rowFee := rows*PaidVertexSampling.liveRowBudget n slots B H W
  obtain ⟨extent,sampleValue,extentValue,extentWidth,represented,heapSize,payloadSize,initPaid⟩ :=
    prepareSharedStorage_spec plan extra
  have sampleCount : prepared.samples = count := sampleValue
  have countFits : count ≤ slots := Nat.le_add_right _ _
  let logical : BinaryPayloadTrie.Store := ⟨extent,.empty⟩
  have heapRoom : prepared.arena.memory.heap.length+count*(rowCells+liveSampleSpan n slots B) ≤ H :=
    Nat.add_le_add_right heapSize _
  have wordRoom : prepared.arena.payloadTotal+count*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ≤ W := by
    change prepared.arena.payloadTotal+W ≤ W
    rw [show prepared.arena.payloadTotal = 0 from payloadSize,Nat.zero_add]
  have ready (arena : AddressedLiveSampleStore.Arena) (stored : BinaryPayloadTrie.Store) (bits : Bits)
      (tracks : arena.Represents stored) (reserved : stored.next = extent)
      (room : arena.memory.heap.length+rowCells ≤ H) (words : arena.payloadTotal+rowWords ≤ W) :
      ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
        one arena bits = some out ∧ out.result = reference bits ∧ out.arena.Represents returned ∧
        returned.next = extent ∧ Extends arena.memory.heap out.arena.memory.heap ∧
        out.arena.memory.heap.length ≤ arena.memory.heap.length+rowCells ∧
        out.arena.payloadTotal ≤ arena.payloadTotal+rowWords ∧ out.transport ≤ rowFee ∧
        ∀ query, value query < count →
          (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read stored query).1 := by
    have rowRange : prepared.samples+rows ≤ value stored.next := by rw [sampleCount,reserved,extentValue]
    have indices : prepared.samples+rows ≤ slots := by rw [sampleCount]
    obtain ⟨out,returned,reached,exactResult,tracked,next,extension,cells,payload,work,untouched⟩ :=
      PaidVertexSampling.fromPlanInArena_spec D setup.costs round setup.trials plan prepared.samples arena stored bits
        (fun _ _ _ _ _ _ found => accounted _ _ _ _ found) (width bits) tracks
        (by simpa only [reserved] using extentWidth) rowRange indices room words
    refine ⟨out,returned,reached,exactResult,tracked,next.trans reserved,extension,cells,payload,work,?_⟩
    intro query earlier
    exact untouched query (Or.inl (by simpa only [sampleCount] using earlier))
  have sampleFields (bits : Bits) (item : (Output n × ℕ) × Bits) (seen : (reference bits).1.1 = some item) :
      item.1.2.size ≤ B ∧ (reference bits).1.2.size ≤ B ∧ (reference bits).2.size ≤ B :=
    ⟨(fields bits item seen).1,width bits,(fields bits item seen).2⟩
  obtain ⟨saved,_,found,summary,_,_,_,_,_,storedPaid,_⟩ :=
    storeSharedSamples_spec one reference score extent sampleFields ready
      (by simpa only [extentValue] using countFits) countFits extentWidth count 0 prepared.arena logical tape
      represented rfl (by simp) heapRoom wordRoom
  refine ⟨saved.work+prepared.work,Nat.add_le_add storedPaid initPaid,?_⟩
  · let observed := observeSummaries count (collectSummariesWithWork score reference count tape)
    let finish := streamResult setup extra dispatch readback (closeSummaries observed)
    have exactPrior : runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape = finish := by
      simp only [runWithPlanFrameStackWork,descend_samples_reference,List.foldl_nil,finish,observed,reference,count,score,setup]
    change (match storeSharedSamples one score prepared.samples 0 prepared.arena tape with
      | none => ((none,0),prepared.work)
      | some saved =>
        let result := streamResult setup extra dispatch readback (closeSummaries saved.summary)
        (result.1,result.2+saved.work+prepared.work)) = _
    rw [← sampleCount] at found
    rw [found]
    let actual := streamResult setup extra dispatch readback (closeSummaries saved.summary)
    change (actual.1,actual.2+saved.work+prepared.work) = _
    have exactResult : actual = finish := congrArg (fun seen : StackedSummary (Output n) =>
      streamResult setup extra dispatch readback (closeSummaries seen)) summary
    rw [exactResult,exactPrior,Nat.add_assoc]

private def runWithRestoredSamplesUsing {n : ℕ} (restore : SampleFrameRestore n) (D : BinaryFractionalGuesses.Input n)
    (score : Output n → (Fraction×ℕ)×ℕ)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  finishSharedStorage setup extra dispatch readback prepared.work
    (storeSharedSamplesBy restore one score prepared.samples prepared.arena tape)

private def runWithRestoredSamples {n : ℕ} (restore : SampleFrameRestore n) (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  runWithRestoredSamplesUsing restore D (BinaryCutPriceSelection.cutScoreWithControl D.costs)
    round draw extra confidence plan dispatch readback tape

private def referenceWithSamplePrices {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback : ℕ) (score : Output n → (Fraction×ℕ)×ℕ)
    (one : Bits → Read ((Output n×ℕ)×Bits)×ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  streamResult setup extra dispatch readback
    (closeSummaries (observeSummaries (extra+1) (collectSummariesWithWork score one (extra+1) tape)))

/-- Use the fixed addition-and-lookup machine for each reached sample read. -/
def runWithFixedSampleLookup {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  runWithRestoredSamples (fun advance => AddressedReverseSampleReadback.reverseFold advance [] [])
    D round draw extra confidence plan dispatch readback tape

/-- Restore the reached samples with one addressed reverse execution and one
streamed decoder before folding their reference scoring results. -/
def runWithStreamedSampleRestoration {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  runWithRestoredSamples restoreStreamedSampleFrames D round draw extra confidence plan dispatch readback tape

private def fixedFrameLoadBudget {R : Type*} [Semiring R] (n slots heap words fees : R) : R :=
  let width := 2*slots
  let size := heap+2*width+3
  let steps := 200*(width+2)^2+2+7*(width+1)+3+4*words+3
  let machine := 280*steps*(size+size+2*steps+1)^2+280*(size+steps+1)*(size+steps+1)
  64*size^3+12+machine+8*words+8*(steps+1)+8+AddressedSampleFrameCodec.payloadBudget n fees

private def fixedReverseReadBudget {R : Type*} [Semiring R] (n slots heap words fees : R) : R :=
  fixedFrameLoadBudget n slots heap words fees+32*(slots+1)+4

private def streamedSampleReadBudget {R : Type*} [Semiring R] (n slots heap words fees : R) : R :=
  let size := heap+2*slots+2
  let steps := 1+slots*(31*slots+4*words+43)
  let machine := 232*steps*(size+size+2*steps+1)^2+232*(size+steps+1)*(size+steps+1)
  64*size^3+8+machine+4*(slots*words)+8*(steps+1)+4*(slots*words)+8+
    AddressedSampleFrameCodec.payloadStreamBudget n slots fees+8

private def sampleRestoreBudget {R : Type*} [Semiring R] (n rows samples fees : R)
    (growth : R → R) (readFee : R → R → R → R → R) : R :=
  let slots := samples+rows
  let heap := 2*slots+2+samples*(rows*PaidVertexSampling.liveRowSpan n slots fees+
    liveSampleSpan n slots fees+growth slots)
  let words := samples*(rows*AddressedRowFrameWords.width n fees+AddressedSampleFrameCodec.payloadWidth n fees)
  let rowFee := rows*PaidVertexSampling.liveRowBudget n slots fees heap words
  samples*(sharedDescentBudget n slots fees heap words rowFee+readFee slots heap words fees)+
    16*(slots+1)^2+sharedStorageSetupBudget rows slots

def fixedSampleLookupBudget {R : Type*} [Semiring R] (n rows samples fees : R) : R :=
  sampleRestoreBudget n rows samples fees (fun slots => 10*slots+6) (fixedReverseReadBudget n)

def streamedSampleRestorationBudget {R : Type*} [Semiring R] (n rows samples fees : R) : R :=
  sampleRestoreBudget n rows samples fees (fun slots => 5*slots+5) (streamedSampleReadBudget n)

set_option maxHeartbeats 2100000 in
private theorem restoreStreamedSampleFrames_spec {n D H W B : ℕ} :
    SampleRestoreContract (n := n) restoreStreamedSampleFrames D H W B (5*D+5)
      (streamedSampleReadBudget n D H W B) := by
  intro step cursor seed paid expected arena store represented canonical counted cursorWidth countWidth heapRoom payloadRoom
    available fields
  cases expected with
  | nil =>
    exact ⟨arena,rfl,represented,Extends.refl _,rfl,by simp,by simp [restoreStreamedSampleFrames]⟩
  | cons first rest =>
    let count := (first::rest).length
    have positive : 1 ≤ count := by simp [count]
    have nonzero : count ≠ 0 := by omega
    have heap : arena.memory.heap.length ≤ H := (Nat.le_add_right _ _).trans heapRoom
    have installed : ∀ j (inside : j < count),
        (BinaryPayloadTrie.read store (count-1-j).bits).1 =
          some (AddressedSampleFrameCodec.writePayload (first::rest)[j]).1 := by
      simpa only [value,Nat.zero_add] using available
    let loaded := AddressedSavedFrameStream.readFrames n arena cursor []
    obtain ⟨next,observed,tracks,extension,sameWords,grows,charged⟩ :=
      AddressedSavedFrameStream.readFrames_spec represented cursor [] (first::rest) canonical counted installed fields
    let cap := AddressedSavedFrameStream.readFramesBudget n D H D W B
    have work : loaded.2 ≤ cap := charged.trans
      (AddressedSavedFrameStream.readFramesBudget_mono cursorWidth heap countWidth payloadRoom)
    have prep : 2*cursor.length+1 ≤ count*(2*D+1) := by
      have monotone : 2*cursor.length+1 ≤ 2*D+1 := by omega
      exact monotone.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*D+1) positive)
    have perRead : count*(3*cursor.length+4) ≤ count*(3*D+4) := Nat.mul_le_mul_left count (by omega)
    have growth : next.memory.heap.length ≤ arena.memory.heap.length+count*(5*D+5) := by
      calc
        _ ≤ arena.memory.heap.length+2*cursor.length+1+count*(3*cursor.length+4) := grows
        _ ≤ arena.memory.heap.length+count*(2*D+1)+count*(3*D+4) := by omega
        _ = _ := by ring
    have exactResult : restoreStreamedSampleFrames step count cursor arena seed paid =
        (some ((first::rest).foldl step seed,next),paid+loaded.2+4*count+4) := by
      simp only [restoreStreamedSampleFrames,nonzero,ite_false,observed,Option.map_some]
      rfl
    rw [exactResult]
    refine ⟨next,rfl,tracks,extension,sameWords,growth,?_⟩
    have times : cap ≤ count*cap := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right cap positive
    change paid+loaded.2+4*count+4 ≤ paid+count*(cap+8)
    rw [Nat.mul_add]
    omega

attribute [local gcongr] PaidVertexSampling.liveRowBudget_mono in
theorem fixedSampleLookupBudget_mono {n n' rows rows' samples samples' fees fees' : ℕ}
    (dimension : n ≤ n') (rowCount : rows ≤ rows') (sampleCount : samples ≤ samples') (width : fees ≤ fees') :
    fixedSampleLookupBudget n rows samples fees ≤ fixedSampleLookupBudget n' rows' samples' fees' := by
  unfold fixedSampleLookupBudget sampleRestoreBudget fixedReverseReadBudget fixedFrameLoadBudget
    sharedDescentBudget sharedStorageSetupBudget
    PaidVertexSampling.liveRowSpan liveSampleSpan liveWriteBudget liveExecutionBudget
    AddressedRowFrameWords.width AddressedSampleFrameCodec.payloadWidth AddressedSampleFrameCodec.payloadBudget
    BinaryRawRational.budget BinaryRowFrameCodec.budget
  dsimp only
  gcongr <;> (unfold AddressedRowFrameWords.width; gcongr)

open Polynomial in
theorem fixedSampleLookupBudget_eval (n rows samples fees : Polynomial ℕ) (x : ℕ) :
    (fixedSampleLookupBudget n rows samples fees).eval x =
      fixedSampleLookupBudget (n.eval x) (rows.eval x) (samples.eval x) (fees.eval x) := by
  simp [fixedSampleLookupBudget,sampleRestoreBudget,fixedReverseReadBudget,fixedFrameLoadBudget,
    sharedDescentBudget,sharedStorageSetupBudget,
    PaidVertexSampling.liveRowSpan,PaidVertexSampling.liveRowBudget_eval,liveSampleSpan,
    liveWriteBudget,liveExecutionBudget,AddressedRowFrameWords.width,AddressedSampleFrameCodec.payloadWidth,
    AddressedSampleFrameCodec.payloadBudget,BinaryRawRational.budget,BinaryRowFrameCodec.budget]

attribute [local gcongr] PaidVertexSampling.liveRowBudget_mono AddressedSampleFrameCodec.payloadStreamBudget_mono in
theorem streamedSampleRestorationBudget_mono {n n' rows rows' samples samples' fees fees' : ℕ}
    (dimension : n ≤ n') (rowCount : rows ≤ rows') (sampleCount : samples ≤ samples') (width : fees ≤ fees') :
    streamedSampleRestorationBudget n rows samples fees ≤ streamedSampleRestorationBudget n' rows' samples' fees' := by
  unfold streamedSampleRestorationBudget sampleRestoreBudget streamedSampleReadBudget sharedDescentBudget
    sharedStorageSetupBudget PaidVertexSampling.liveRowSpan liveSampleSpan liveWriteBudget liveExecutionBudget
    AddressedRowFrameWords.width AddressedSampleFrameCodec.payloadWidth AddressedSampleFrameCodec.payloadBudget
    BinaryRawRational.budget BinaryRowFrameCodec.budget
  dsimp only
  gcongr <;> (unfold AddressedRowFrameWords.width; gcongr)

open Polynomial in
theorem streamedSampleRestorationBudget_eval (n rows samples fees : Polynomial ℕ) (x : ℕ) :
    (streamedSampleRestorationBudget n rows samples fees).eval x =
      streamedSampleRestorationBudget (n.eval x) (rows.eval x) (samples.eval x) (fees.eval x) := by
  simp [streamedSampleRestorationBudget,sampleRestoreBudget,streamedSampleReadBudget,sharedDescentBudget,
    sharedStorageSetupBudget,PaidVertexSampling.liveRowSpan,PaidVertexSampling.liveRowBudget_eval,liveSampleSpan,
    liveWriteBudget,liveExecutionBudget,AddressedRowFrameWords.width,AddressedSampleFrameCodec.payloadWidth,
    AddressedSampleFrameCodec.payloadBudget,AddressedSampleFrameCodec.payloadStreamBudget_eval,
    BinaryRawRational.budget,BinaryRowFrameCodec.budget]

private def RowsInArena {n : ℕ} (rows B : ℕ) (one : ℕ → ArenaSample n)
    (reference : Bits → Read ((Output n×ℕ)×Bits)×ℕ) : Prop :=
  ∀ {D H W : ℕ} (index : ℕ) (arena : AddressedLiveSampleStore.Arena)
    (logical : BinaryPayloadTrie.Store) (tape : Bits),
    arena.Represents logical → logical.next.length ≤ D →
    index+rows ≤ value logical.next → index+rows ≤ D →
    arena.memory.heap.length+rows*PaidVertexSampling.liveRowSpan n D B ≤ H →
    arena.payloadTotal+rows*AddressedRowFrameWords.width n B ≤ W →
    ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
      one index arena tape = some out ∧ out.result = reference tape ∧ out.arena.Represents returned ∧
      returned.next = logical.next ∧ Extends arena.memory.heap out.arena.memory.heap ∧
      out.arena.memory.heap.length ≤ arena.memory.heap.length+rows*PaidVertexSampling.liveRowSpan n D B ∧
      out.arena.payloadTotal ≤ arena.payloadTotal+rows*AddressedRowFrameWords.width n B ∧
      out.transport ≤ rows*PaidVertexSampling.liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+rows ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1

private theorem preparedSharedSamples_spec {n B : ℕ}
    (restore : SampleFrameRestore n) (growth : ℕ → ℕ) (readFee : ℕ → ℕ → ℕ → ℕ → ℕ)
    (valid : ∀ D H W B, SampleRestoreContract restore D H W B (growth D) (readFee D H W B))
    (plan : PhysicalCoverReader.Plan n) (extra : ℕ) (one : ℕ → ArenaSample n)
    (reference : Bits → Read ((Output n×ℕ)×Bits)×ℕ)
    (readyRows : RowsInArena (ChargedPhysicalVertexSolver.rowsCount plan) B one reference)
    (fits : ∀ bits item, (reference bits).1.1 = some item →
      item.1.2.size ≤ B ∧ (reference bits).1.2.size ≤ B ∧ (reference bits).2.size ≤ B)
    (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n))
    (tape : Bits) :
    let prepared := prepareSharedStorage plan extra
    let pending := descendSamples reference (extra+1) tape []
    ∃ saved : StoredLiveSamples n,
      storeSharedSamplesUsing restore (one prepared.samples) step prepared.samples prepared.arena tape = some saved ∧
      saved.summary = (pending.2.map sampleWord).foldl step pending.1 ∧
      saved.work+prepared.work ≤
        sampleRestoreBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B growth readFee := by
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  let count := extra+1
  let slots := count+rows
  let prepared := prepareSharedStorage plan extra
  let rowCells := rows*PaidVertexSampling.liveRowSpan n slots B
  let rowWords := rows*AddressedRowFrameWords.width n B
  let H := 2*slots+2+count*(rowCells+liveSampleSpan n slots B+growth slots)
  let W := count*(rowWords+AddressedSampleFrameCodec.payloadWidth n B)
  let rowFee := rows*PaidVertexSampling.liveRowBudget n slots B H W
  obtain ⟨extent,sampleCount,extentValue,extentWidth,represented,heapSize,payloadSize,initPaid⟩ :=
    prepareSharedStorage_spec plan extra
  have countFits : count ≤ slots := Nat.le_add_right _ _
  let logical : BinaryPayloadTrie.Store := ⟨extent,.empty⟩
  have heapRoom : prepared.arena.memory.heap.length+count*(rowCells+liveSampleSpan n slots B+growth slots) ≤ H :=
    Nat.add_le_add_right heapSize _
  have wordRoom : prepared.arena.payloadTotal+count*(rowWords+AddressedSampleFrameCodec.payloadWidth n B) ≤ W := by
    change prepared.arena.payloadTotal+W ≤ W
    rw [show prepared.arena.payloadTotal = 0 from payloadSize,Nat.zero_add]
  have ready (arena : AddressedLiveSampleStore.Arena) (stored : BinaryPayloadTrie.Store) (bits : Bits)
      (tracks : arena.Represents stored) (reserved : stored.next = extent)
      (room : arena.memory.heap.length+rowCells ≤ H) (words : arena.payloadTotal+rowWords ≤ W) :
      ∃ (out : PaidVertexSampling.ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
        one prepared.samples arena bits = some out ∧ out.result = reference bits ∧ out.arena.Represents returned ∧
        returned.next = extent ∧ Extends arena.memory.heap out.arena.memory.heap ∧
        out.arena.memory.heap.length ≤ arena.memory.heap.length+rowCells ∧
        out.arena.payloadTotal ≤ arena.payloadTotal+rowWords ∧ out.transport ≤ rowFee ∧
        ∀ query, value query < count →
          (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read stored query).1 := by
    have rowRange : prepared.samples+rows ≤ value stored.next := by rw [sampleCount,reserved,extentValue]
    have indices : prepared.samples+rows ≤ slots := by rw [sampleCount]
    obtain ⟨out,returned,reached,exactResult,tracked,next,extension,cells,payload,work,untouched⟩ :=
      readyRows prepared.samples arena stored bits tracks (by simpa only [reserved] using extentWidth)
        rowRange indices room words
    refine ⟨out,returned,reached,exactResult,tracked,next.trans reserved,extension,cells,payload,work,?_⟩
    intro query earlier
    have beforeRows : value query < prepared.samples := by
      rw [sampleCount]
      exact earlier
    exact untouched query (Or.inl beforeRows)
  obtain ⟨saved,_,stored,folded,_,_,_,_,_,storedPaid⟩ :=
    storeSharedSamplesUsing_spec restore _ _ (valid slots H W B) (one prepared.samples) reference step extent fits ready
      (by simpa only [extentValue] using countFits) countFits extentWidth count prepared.arena logical tape
      represented rfl le_rfl heapRoom wordRoom
  have sameCount := congrArg (fun k => storeSharedSamplesUsing restore (one prepared.samples) step k prepared.arena tape)
    (show prepared.samples = count from sampleCount)
  exact ⟨saved,sameCount.trans stored,folded,Nat.add_le_add storedPaid initPaid⟩

set_option maxHeartbeats 2500000 in
private theorem runWithRestoredSamplesUsing_refines {n B : ℕ}
    (restore : SampleFrameRestore n) (growth : ℕ → ℕ) (readFee : ℕ → ℕ → ℕ → ℕ → ℕ)
    (valid : ∀ D H W B, SampleRestoreContract restore D H W B (growth D) (readFee D H W B))
   (D : BinaryFractionalGuesses.Input n)
    (score : Output n → (Fraction×ℕ)×ℕ)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let one := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
    let prior := referenceWithSamplePrices setup extra dispatch readback score one tape
    ∃ work ≤ sampleRestoreBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B growth readFee,
      runWithRestoredSamplesUsing restore D score round draw extra confidence plan dispatch readback tape =
        (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let count := extra+1
  let prepared := prepareSharedStorage plan extra
  let one : ℕ → ArenaSample n := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan
  have readyRows : RowsInArena (ChargedPhysicalVertexSolver.rowsCount plan) B one reference := by
    intro W H P index arena logical bits represented extent range indices heap words
    exact PaidVertexSampling.fromPlanInArena_spec D setup.costs round setup.trials plan index arena logical bits
      (fun _ _ _ _ _ _ reached => accounted _ _ _ _ reached) (width bits) represented extent range indices heap words
  have sampleFields (bits : Bits) (item : (Output n × ℕ) × Bits) (seen : (reference bits).1.1 = some item) :
      item.1.2.size ≤ B ∧ (reference bits).1.2.size ≤ B ∧ (reference bits).2.size ≤ B :=
    ⟨(fields bits item seen).1,width bits,(fields bits item seen).2⟩
  let step := fun summary frame => resumeSample score summary (wordSample frame)
  obtain ⟨saved,kept,folded,storedPaid⟩ :=
    preparedSharedSamples_spec restore growth readFee valid plan extra one reference readyRows sampleFields step tape
  have found : storeSharedSamplesBy restore (one prepared.samples) score prepared.samples prepared.arena tape = some saved :=
    kept
  have summary : saved.summary = observeSummaries count (collectSummariesWithWork score reference count tape) := by
    rw [folded]
    simpa only [step,List.foldl_map,Function.comp_def,wordSample_sampleWord,List.foldl_nil] using
      descend_samples_reference score reference count tape ([] : List (PendingSample (Output n)))
  refine ⟨saved.work+prepared.work,storedPaid,?_⟩
  change (match storeSharedSamplesBy restore (one prepared.samples) score prepared.samples prepared.arena tape with
    | none => ((none,0),prepared.work)
    | some saved =>
      let result := streamResult setup extra dispatch readback (closeSummaries saved.summary)
      (result.1,result.2+saved.work+prepared.work)) = _
  rw [found]
  let actual := streamResult setup extra dispatch readback (closeSummaries saved.summary)
  change (actual.1,actual.2+saved.work+prepared.work) = _
  have exactResult : actual = referenceWithSamplePrices setup extra dispatch readback score reference tape :=
    congrArg (fun seen : StackedSummary (Output n) =>
      streamResult setup extra dispatch readback (closeSummaries seen)) summary
  rw [exactResult,Nat.add_assoc]

private theorem runWithRestoredSamples_refines {n B : ℕ}
    (restore : SampleFrameRestore n) (growth : ℕ → ℕ) (readFee : ℕ → ℕ → ℕ → ℕ → ℕ)
    (valid : ∀ D H W B, SampleRestoreContract restore D H W B (growth D) (readFee D H W B))
    (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    let prior := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ sampleRestoreBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B growth readFee,
      runWithRestoredSamples restore D round draw extra confidence plan dispatch readback tape =
        (prior.1,prior.2+work) := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  have earlier : referenceWithSamplePrices setup extra dispatch readback score reference tape =
      runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape := by
    simp only [referenceWithSamplePrices,runWithPlanFrameStackWork,descend_samples_reference,List.foldl_nil,
      setup,score,reference]
  obtain ⟨work,bound,ran⟩ := runWithRestoredSamplesUsing_refines restore growth readFee valid
    D score round draw extra confidence plan dispatch readback tape accounted width fields
  refine ⟨work,bound,?_⟩
  change runWithRestoredSamplesUsing restore D score round draw extra confidence plan dispatch readback tape =
    ((referenceWithSamplePrices setup extra dispatch readback score reference tape).1,
      (referenceWithSamplePrices setup extra dispatch readback score reference tape).2+work) at ran
  rwa [earlier] at ran

theorem runWithFixedSampleLookup_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    let prior := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ fixedSampleLookupBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B,
      runWithFixedSampleLookup D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) := by
  let restore : SampleFrameRestore n := fun step => AddressedReverseSampleReadback.reverseFold step [] []
  have valid (D H W B : ℕ) : SampleRestoreContract restore D H W B (10*D+6) (fixedReverseReadBudget n D H W B) := by
    intro step cursor initial paid expected saved store tracks _ count width _ room mass entries frameFields
    exact AddressedReverseSampleReadback.reverseFold_spec step [] [] cursor initial paid expected
      tracks count (by simp) width room mass entries frameFields
  exact runWithRestoredSamples_refines restore _ _ valid D round draw extra confidence plan dispatch readback tape
    accounted width fields

theorem runWithStreamedSampleRestoration_refines {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (width : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (fields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    let prior := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
    ∃ work ≤ streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B,
      runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape = (prior.1,prior.2+work) := by
  exact runWithRestoredSamples_refines restoreStreamedSampleFrames (fun slots => 5*slots+5)
    (streamedSampleReadBudget n) (fun _ _ _ _ => restoreStreamedSampleFrames_spec)
    D round draw extra confidence plan dispatch readback tape accounted width fields

attribute [local gcongr] PaidVertexSampling.liveRowBudget_mono in
theorem sharedLiveStorageBudget_mono {n n' rows rows' samples samples' fees fees' : ℕ}
    (dimension : n ≤ n') (rowCount : rows ≤ rows') (sampleCount : samples ≤ samples') (width : fees ≤ fees') :
    sharedLiveStorageBudget n rows samples fees ≤ sharedLiveStorageBudget n' rows' samples' fees' := by
  unfold sharedLiveStorageBudget sharedStorageSetupBudget PaidVertexSampling.liveRowSpan
    liveSampleSpan liveSampleBudget liveWriteBudget liveReadBudget liveExecutionBudget
    AddressedRowFrameWords.width AddressedSampleFrameCodec.payloadWidth
    AddressedSampleFrameCodec.payloadBudget BinaryRawRational.budget BinaryRowFrameCodec.budget
  dsimp only
  gcongr <;> (unfold AddressedRowFrameWords.width; gcongr)

open Polynomial in
theorem sharedLiveStorageBudget_eval (n rows samples fees : Polynomial ℕ) (x : ℕ) :
    (sharedLiveStorageBudget n rows samples fees).eval x =
      sharedLiveStorageBudget (n.eval x) (rows.eval x) (samples.eval x) (fees.eval x) := by
  simp [sharedLiveStorageBudget,sharedStorageSetupBudget,PaidVertexSampling.liveRowSpan,
    PaidVertexSampling.liveRowBudget_eval,liveSampleSpan,liveSampleBudget,liveWriteBudget,
    liveReadBudget,liveExecutionBudget,AddressedRowFrameWords.width,AddressedSampleFrameCodec.payloadWidth,
    AddressedSampleFrameCodec.payloadBudget,BinaryRawRational.budget,BinaryRowFrameCodec.budget]

set_option maxHeartbeats 2500000 in
theorem runWithSharedLiveStorage_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithLiveSampleStorage D round draw extra confidence plan dispatch readback tape
    let actual := runWithSharedLiveStorage D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      sharedLiveStorageBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let score := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let addressed := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  let earlier := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
  let later := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
  have each (bits : Bits) : (reference bits).1 = (addressed bits).1 ∧ (reference bits).2 ≤ (addressed bits).2 := by
    obtain ⟨work,_,compared⟩ := PaidVertexSampling.fromPlanWithAddressedStack_refines
      D setup.costs round setup.trials plan bits (fun _ _ _ _ _ _ found => accounted _ _ _ _ found)
    rw [show addressed bits = ((reference bits).1,(reference bits).2+work) from compared]
    exact ⟨rfl,Nat.le_add_right _ _⟩
  have width (bits : Bits) : (reference bits).1.2.size ≤ B := by
    rw [(each bits).1]
    let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
    have first : (addressed bits).1.2 ≤ run.1.2 :=
      (firstAddressedSample_paid D round draw extra confidence plan dispatch readback bits).1
    have bound : run.1.2+run.2 ≤ B := paid bits
    exact (BinaryNaturalOperations.size_le_self _).trans (first.trans (by omega))
  have fields (bits : Bits) (item : (Output n × ℕ) × Bits) (seen : (reference bits).1.1 = some item) :
      item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B := by
    have seenAddressed : (addressed bits).1.1 = some item := by
      rw [← (each bits).1]
      exact seen
    obtain ⟨selected,_,measured⟩ := addressedSampleFields_fit D round draw extra confidence
      plan dispatch readback accounted paid bits item seenAddressed
    exact ⟨selected,(Nat.size_le_size (each bits).2).trans measured⟩
  obtain ⟨readEqual,measured⟩ := collectWithCharges_refines () (pushSummary score) addressed reference (extra+1)
    (fun bits => (each bits).1) tape
  let prior := collectSummariesWithWork score reference (extra+1) tape
  let current := collectSummariesWithWork score addressed (extra+1) tape
  have readSame : prior.1 = current.1 := readEqual
  have noMore : prior.2 ≤ current.2 := by
    simpa only [prior,current,collectSummariesWithWork,Nat.mul_zero,Nat.add_zero] using measured 0
      (fun bits => by simpa only [Nat.add_zero] using (each bits).2)
  have ordered : earlier.1 = later.1 ∧ earlier.2 ≤ later.2 := by
    simp only [earlier,later,runWithPlanFrameStackWork,runWithPlanAddressedStackWork,
      descend_samples_reference,List.foldl_nil,close_observed]
    change (streamResult setup extra dispatch readback prior).1 =
      (streamResult setup extra dispatch readback current).1 ∧
        (streamResult setup extra dispatch readback prior).2 ≤ (streamResult setup extra dispatch readback current).2
    simp only [streamResult,readSame,true_and]
    omega
  obtain ⟨extraWork,workBound,result⟩ :=
    runWithSharedLiveStorage_refines D round draw extra confidence plan dispatch readback tape accounted width fields
  obtain ⟨previousWork,_,previous⟩ :=
    runWithLiveSampleStorage_refines_of_paid D round draw extra confidence plan dispatch readback tape accounted paid
  dsimp only at result previous ⊢
  rw [result,previous]
  refine ⟨ordered.1,?_⟩
  change earlier.2+extraWork ≤ later.2+previousWork+_
  omega

set_option maxHeartbeats 2500000 in
private theorem addressed_frame_widths_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
    (∀ bits, (reference bits).1.2.size ≤ B) ∧
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let addressed := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  have each (bits : Bits) : (reference bits).1 = (addressed bits).1 ∧ (reference bits).2 ≤ (addressed bits).2 := by
    obtain ⟨work,_,compared⟩ := PaidVertexSampling.fromPlanWithAddressedStack_refines
      D setup.costs round setup.trials plan bits (fun _ _ _ _ _ _ found => accounted _ _ _ _ found)
    rw [show addressed bits = ((reference bits).1,(reference bits).2+work) from compared]
    exact ⟨rfl,Nat.le_add_right _ _⟩
  have width (bits : Bits) : (reference bits).1.2.size ≤ B := by
    rw [(each bits).1]
    let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
    have first : (addressed bits).1.2 ≤ run.1.2 :=
      (firstAddressedSample_paid D round draw extra confidence plan dispatch readback bits).1
    have bound : run.1.2+run.2 ≤ B := paid bits
    exact (BinaryNaturalOperations.size_le_self _).trans (first.trans (by omega))
  have fields (bits : Bits) (item : (Output n × ℕ) × Bits) (seen : (reference bits).1.1 = some item) :
      item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B := by
    have seenAddressed : (addressed bits).1.1 = some item := by
      rw [← (each bits).1]
      exact seen
    obtain ⟨selected,_,measured⟩ := addressedSampleFields_fit D round draw extra confidence
      plan dispatch readback accounted paid bits item seenAddressed
    exact ⟨selected,(Nat.size_le_size (each bits).2).trans measured⟩
  exact ⟨width,fields⟩

set_option maxHeartbeats 2500000 in
private theorem runWithRestoredSamples_refines_of_paid {n B : ℕ}
    (restore : SampleFrameRestore n) (growth : ℕ → ℕ) (readFee : ℕ → ℕ → ℕ → ℕ → ℕ)
    (valid : ∀ D H W B, SampleRestoreContract restore D H W B (growth D) (readFee D H W B))
    (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithChargedSampleReadback D round draw extra confidence plan dispatch readback tape
    let actual := runWithRestoredSamples restore D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      sampleRestoreBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B growth readFee := by
  let earlier := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
  obtain ⟨width,fields⟩ := addressed_frame_widths_of_paid D round draw extra confidence plan dispatch readback
    accounted paid
  obtain ⟨extraWork,workBound,result⟩ :=
    runWithRestoredSamples_refines restore growth readFee valid D round draw extra confidence plan dispatch readback tape accounted width fields
  obtain ⟨sharedWork,_,shared⟩ :=
    runWithSharedLiveStorage_refines D round draw extra confidence plan dispatch readback tape accounted width fields
  obtain ⟨cursorWork,_,previous⟩ :=
    runWithChargedSampleReadback_refines D round draw extra confidence plan dispatch readback tape
  dsimp only at result shared previous ⊢
  rw [result,previous,shared]
  refine ⟨rfl,?_⟩
  change earlier.2+extraWork ≤ earlier.2+sharedWork+cursorWork+_
  omega

theorem runWithFixedSampleLookup_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithChargedSampleReadback D round draw extra confidence plan dispatch readback tape
    let actual := runWithFixedSampleLookup D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      fixedSampleLookupBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B := by
  let restore : SampleFrameRestore n := fun step => AddressedReverseSampleReadback.reverseFold step [] []
  have valid (D H W B : ℕ) : SampleRestoreContract restore D H W B (10*D+6) (fixedReverseReadBudget n D H W B) := by
    intro step cursor initial paid expected saved store tracks _ count width _ room mass entries frameFields
    exact AddressedReverseSampleReadback.reverseFold_spec step [] [] cursor initial paid expected
      tracks count (by simp) width room mass entries frameFields
  exact runWithRestoredSamples_refines_of_paid restore _ _ valid
    D round draw extra confidence plan dispatch readback tape accounted paid

theorem runWithStreamedSampleRestoration_refines_of_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B) :
    let prior := runWithChargedSampleReadback D round draw extra confidence plan dispatch readback tape
    let actual := runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B := by
  exact runWithRestoredSamples_refines_of_paid restoreStreamedSampleFrames (fun slots => 5*slots+5)
    (streamedSampleReadBudget n) (fun _ _ _ _ => restoreStreamedSampleFrames_spec)
    D round draw extra confidence plan dispatch readback tape accounted paid

private abbrev SamplePriceView (A : Type) := Option (Option (A×Fraction)×Bits)

private def viewSummaryPrice {A : Type} (summary : SampleSummary A) : A×Fraction :=
  (summary.minimum.1.value,summary.minimum.1.price)

private def viewStackedPrice {A : Type} (summary : StackedSummary A) : SamplePriceView A :=
  summary.1.1.map fun (selected,tape) => (selected.map viewSummaryPrice,tape)

private def prependPrice {A : Type} (score : A → Fraction) (first : A) :
    Option (A×Fraction) → A×Fraction
  | none => (first,score first)
  | some tail => if (BinaryRational.le (score first) tail.2).1 then (first,score first) else tail

private theorem resumeSample_price_view {A : Type} (score : A → (Fraction×ℕ)×ℕ)
    (prior : StackedSummary A) (first : PendingSample A) :
    viewStackedPrice (resumeSample score prior first) =
      (viewStackedPrice prior).map fun (selected,tape) =>
        (some (prependPrice (fun a => (score a).1.1) first.first.1 selected),tape) := by
  cases found : prior.1.1 with
  | none => simp only [viewStackedPrice,resumeSample,found,Option.map_none]
  | some row =>
    obtain ⟨selected,tape⟩ := row
    cases selected with
    | none =>
      simp only [viewStackedPrice,resumeSample,found,Option.map_some,Option.map_none,
        pushSummary,viewSummaryPrice,BinaryCutPriceSelection.minimumLast,prependPrice]
    | some selected =>
      simp only [viewStackedPrice,resumeSample,found,Option.map_some,pushSummary,viewSummaryPrice,
        BinaryCutPriceSelection.minimumPrepend,prependPrice]
      split <;> rfl

private theorem foldSamplePrices_agree {n : ℕ} (next old : Output n → (Fraction×ℕ)×ℕ)
    (same : ∀ cut, (next cut).1.1=(old cut).1.1)
    (frames : List (AddressedSampleFrameCodec.Frame n)) (nextSeed oldSeed : StackedSummary (Output n))
    (equal : viewStackedPrice nextSeed=viewStackedPrice oldSeed) :
    viewStackedPrice (frames.foldl (fun s frame => resumeSample next s (wordSample frame)) nextSeed) =
      viewStackedPrice (frames.foldl (fun s frame => resumeSample old s (wordSample frame)) oldSeed) := by
  induction frames generalizing nextSeed oldSeed with
  | nil => exact equal
  | cons frame frames ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [resumeSample_price_view,resumeSample_price_view,equal,show (fun cut => (next cut).1.1)=
      (fun cut => (old cut).1.1) from funext same]

private def restoredPriceView {n : ℕ}
    (restored : Read (StackedSummary (Output n)×AddressedLiveSampleStore.Arena)) :
    Option (SamplePriceView (Output n)) :=
  restored.1.map fun pair => viewStackedPrice pair.1

private theorem streamedRestore_prices_agree {n : ℕ} (next old : Output n → (Fraction×ℕ)×ℕ)
    (same : ∀ cut, (next cut).1.1=(old cut).1.1) (count : ℕ) (cursor : Bits)
    (arena : AddressedLiveSampleStore.Arena) (seed : StackedSummary (Output n)) (paid : ℕ) :
    restoredPriceView (restoreStreamedSampleFrames (fun s frame => resumeSample next s (wordSample frame))
        count cursor arena seed paid) =
      restoredPriceView (restoreStreamedSampleFrames (fun s frame => resumeSample old s (wordSample frame))
        count cursor arena seed paid) := by
  by_cases has : count=0
  · simp only [restoredPriceView,restoreStreamedSampleFrames,has,ite_true]
  · simp only [restoredPriceView,restoreStreamedSampleFrames,has,ite_false]
    cases found : (AddressedSavedFrameStream.readFrames n arena cursor []).1 with
    | none => simp only [Option.map_none]
    | some pair =>
      obtain ⟨frames,arena'⟩ := pair
      simp only [Option.map_some,Option.some.injEq]
      exact foldSamplePrices_agree next old same frames seed seed rfl

private def savedPriceView {n : ℕ} (stored : Option (StoredLiveSamples n)) :
    Option (SamplePriceView (Output n)) :=
  stored.map fun result => viewStackedPrice result.summary

private theorem storeSharedSamplePrices_agree {n : ℕ} (one : ArenaSample n)
    (next old : Output n → (Fraction×ℕ)×ℕ) (same : ∀ cut, (next cut).1.1=(old cut).1.1)
    (count : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    savedPriceView (storeSharedSamplesBy restoreStreamedSampleFrames one next count arena tape) =
      savedPriceView (storeSharedSamplesBy restoreStreamedSampleFrames one old count arena tape) := by
  unfold storeSharedSamplesBy storeSharedSamplesUsing
  cases found : descendSharedSamples one count 0 arena tape 0 with
  | none => rfl
  | some reached =>
    let cursor := DirectNaturalView.encode reached.next
    let meter := reached.stored.work+cursor.2
    let replacement := restoreStreamedSampleFrames (fun s frame => resumeSample next s (wordSample frame))
      reached.next cursor.1 reached.stored.arena reached.stored.summary meter
    let reference := restoreStreamedSampleFrames (fun s frame => resumeSample old s (wordSample frame))
      reached.next cursor.1 reached.stored.arena reached.stored.summary meter
    have view : restoredPriceView replacement=restoredPriceView reference :=
      streamedRestore_prices_agree next old same _ _ _ _ _
    change savedPriceView (replacement.1.bind (fun (summary,arena) => some ⟨summary,arena,replacement.2⟩)) =
      savedPriceView (reference.1.bind (fun (summary,arena) => some ⟨summary,arena,reference.2⟩))
    cases left : replacement.1 with
    | none =>
      cases right : reference.1 with
      | none => rfl
      | some prior => simp only [restoredPriceView,left,right,Option.map_none,Option.map_some,reduceCtorEq] at view
    | some current =>
      cases right : reference.1 with
      | none => simp only [restoredPriceView,left,right,Option.map_none,Option.map_some,reduceCtorEq] at view
      | some prior =>
        obtain ⟨a,arenaA⟩ := current
        obtain ⟨b,arenaB⟩ := prior
        simp only [restoredPriceView,left,right,Option.map_some] at view
        simpa only [savedPriceView,Option.bind_some,Option.map_some] using view

private def selectPriceOutput {A : Type} (summary : SamplePriceView A) : Option (A×Bits) :=
  summary.bind fun (value,suffix) => value.map fun winner => (winner.1,suffix)

private theorem finishSharedStorage_price_view {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback initial : ℕ) (stored : Option (StoredLiveSamples n)) :
    ((finishSharedStorage setup extra dispatch readback initial stored).1.1.map
        PhysicalAmplifiedVertexSolver.Result.observe) =
      (savedPriceView stored).bind selectPriceOutput := by
  cases stored with
  | none => rfl
  | some stored =>
    cases selected : stored.summary.1.1 with
    | none =>
      simp only [finishSharedStorage,streamResult,closeSummaries,selected,Option.map_none,Option.bind_none,
        savedPriceView,Option.map_some,Option.bind_some,selectPriceOutput,viewStackedPrice]
      rfl
    | some packet =>
      obtain ⟨choice,suffix⟩ := packet
      cases choice <;>
        simp only [finishSharedStorage,streamResult,closeSummaries,selected,Option.map_none,
          savedPriceView,Option.map_some,Option.bind_some,selectPriceOutput,viewStackedPrice,
          finishCalculated,PhysicalAmplifiedVertexSolver.Result.observe,viewSummaryPrice]
      all_goals rfl

def runWithMachinePriceSums {n : ℕ} (D : BinaryFractionalGuesses.Input n) (width : ℕ)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  runWithRestoredSamplesUsing restoreStreamedSampleFrames D
    (AddressedMachineCutPrices.scoreWithWork D.costs width) round draw extra confidence plan dispatch readback tape

theorem runWithMachinePriceSums_observe {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) (positive : 1≤width)
    (fields : ∀ i, StoredBounded (get D.costs i) width) :
    (runWithMachinePriceSums D width round draw extra confidence plan dispatch readback tape).1.1.map
        PhysicalAmplifiedVertexSolver.Result.observe =
      (runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape).1.1.map
        PhysicalAmplifiedVertexSolver.Result.observe := by
  simp only [runWithMachinePriceSums,runWithStreamedSampleRestoration,runWithRestoredSamples,
    runWithRestoredSamplesUsing,finishSharedStorage_price_view]
  rw [storeSharedSamplePrices_agree _ _ _
    (fun cut => (AddressedMachineCutPrices.scoreWithWork_spec D.costs cut positive fields).1)]

private theorem summarize_shared_fees {A : Type} (next old : A → (Fraction×ℕ)×ℕ) (k : ℕ)
    (items : Fin (k+1) → A×ℕ) :
    (summarize next (k+1) items : SampleSummary A).fees =
      (summarize old (k+1) items : SampleSummary A).fees := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let previous : SampleSummary A := summarize next (k+1) (Fin.tail items)
    let reference : SampleSummary A := summarize old (k+1) (Fin.tail items)
    have matching : previous.fees = reference.fees := ih (Fin.tail items)
    change ((BinaryNaturalOperations.add (items 0).2 previous.fees.1).1,
        previous.fees.2+(BinaryNaturalOperations.add (items 0).2 previous.fees.1).2+4) =
      ((BinaryNaturalOperations.add (items 0).2 reference.fees.1).1,
        reference.fees.2+(BinaryNaturalOperations.add (items 0).2 reference.fees.1).2+4)
    rw [matching]

private theorem replaceSummary_paid {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback collected restored priceFee priceWork : ℕ) (suffix : Bits)
    (new old : SampleSummary (Output n))
    (same : new.fees.2=old.fees.2) (priceBound : new.minimum.1.charge≤priceFee)
    (workBound : new.minimum.2≤priceWork) :
    let before := streamResult setup extra dispatch readback ((some (old,suffix),collected),restored)
    let after := streamResult setup extra dispatch readback ((some (new,suffix),collected),restored)
    after.1.2 ≤ before.1.2+priceFee ∧
      after.2 ≤ before.2+priceWork+2*(BinaryRawRational.budget (before.1.2+priceFee)+4)+8 := by
  let copy := 20*(extra+1)^2+5
  let oldCharge := old.minimum.1.charge+copy
  let newCharge := new.minimum.1.charge+copy
  let oldSelected := BinaryNaturalOperations.add collected oldCharge
  let newSelected := BinaryNaturalOperations.add collected newCharge
  let oldTotal := BinaryNaturalOperations.add setup.paid oldSelected.1
  let newTotal := BinaryNaturalOperations.add setup.paid newSelected.1
  let cap := oldTotal.1+priceFee
  have oldValue : oldTotal.1 = setup.paid+(collected+oldCharge) := by
    simp only [oldTotal,oldSelected,BinaryNaturalOperations.add_value]
  have newValue : newTotal.1 = setup.paid+(collected+newCharge) := by
    simp only [newTotal,newSelected,BinaryNaturalOperations.add_value]
  have newPart : newSelected.1 = collected+newCharge := BinaryNaturalOperations.add_value ..
  have chargeFits : newCharge ≤ oldCharge+priceFee := by
    dsimp only [newCharge,oldCharge]
    omega
  have totalFits : newTotal.1 ≤ cap := by
    unfold cap
    rw [newValue,oldValue]
    omega
  have fitsCollected : collected.size≤cap := (BinaryNaturalOperations.size_le_self _).trans (by
    unfold cap
    rw [oldValue]
    omega)
  have fitsCharge : newCharge.size≤cap := (BinaryNaturalOperations.size_le_self _).trans (by
    unfold cap
    rw [oldValue]
    omega)
  have fitsSetup : setup.paid.size≤cap := (BinaryNaturalOperations.size_le_self _).trans (by
    unfold cap
    rw [oldValue]
    omega)
  have fitsSelected : newSelected.1.size≤cap := (BinaryNaturalOperations.size_le_self _).trans (by
    rw [newPart]
    unfold cap
    rw [oldValue]
    omega)
  have measuredFirst : newSelected.2≤BinaryRawRational.budget cap+4 :=
    BinaryNaturalOperations.add_paid fitsCollected fitsCharge
  have measuredLast : newTotal.2≤BinaryRawRational.budget cap+4 :=
    BinaryNaturalOperations.add_paid fitsSetup fitsSelected
  change newTotal.1 ≤ cap ∧
    restored+newSelected.2+newTotal.2+8+(new.minimum.2+new.fees.2) ≤
      restored+oldSelected.2+oldTotal.2+8+(old.minimum.2+old.fees.2)+priceWork+
        2*(BinaryRawRational.budget cap+4)+8
  exact ⟨totalFits,by omega⟩

def machineSamplePriceBudget {R : Type*} [Semiring R] (n width extra earlier : R) : R :=
  MachineSamplePriceFold.budget n width extra+
    2*(BinaryRawRational.budget (earlier+MachineSamplePriceFold.selectionFee n width extra)+4)+8

private theorem referenceMachinePrices_paid {n width : ℕ} (costs : Row n)
    (setup : BinaryAmplificationPreparation.Prepared n) (extra dispatch readback : ℕ)
    (one : Bits → Read ((Output n×ℕ)×Bits)×ℕ) (tape : Bits) (positive : 1≤width)
    (fields : ∀ i, StoredBounded (get costs i) width) :
    let before := referenceWithSamplePrices setup extra dispatch readback
      (BinaryCutPriceSelection.cutScoreWithControl costs) one tape
    let after := referenceWithSamplePrices setup extra dispatch readback
      (AddressedMachineCutPrices.scoreWithWork costs width) one tape
    after.1.2 ≤ before.1.2+MachineSamplePriceFold.selectionFee n width extra ∧
      after.2 ≤ before.2+machineSamplePriceBudget n width extra before.1.2 := by
  simp only [referenceWithSamplePrices,close_observed,collectSummariesWithWork_reference]
  cases found : (sampleItemsWithWork one (extra+1) tape).1.1 with
  | none =>
    simp only [Option.map_none]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | some sampled =>
    obtain ⟨items,suffix⟩ := sampled
    let next := AddressedMachineCutPrices.scoreWithWork costs width
    let prior := BinaryCutPriceSelection.cutScoreWithControl costs
    let current : SampleSummary (Output n) := summarize next (extra+1) items
    let old : SampleSummary (Output n) := summarize prior (extra+1) items
    obtain ⟨charge,work⟩ := MachineSamplePriceFold.minimum_paid costs extra (fun i => (items i).1) positive fields
    have currentMinimum : current.minimum=MachineSamplePriceFold.minimum costs width extra (fun i => (items i).1) := by
      unfold current MachineSamplePriceFold.minimum
      exact summarize_minimum next extra items
    have currentCharge : current.minimum.1.charge≤MachineSamplePriceFold.selectionFee n width extra := by
      rw [currentMinimum]
      exact charge
    have currentWork : current.minimum.2≤MachineSamplePriceFold.budget n width extra := by
      rw [currentMinimum]
      exact work
    have feeWork : current.fees.2=old.fees.2 := congrArg Prod.snd (summarize_shared_fees next prior extra items)
    have paid := replaceSummary_paid setup extra dispatch readback
      (sampleItemsWithWork one (extra+1) tape).1.2 (sampleItemsWithWork one (extra+1) tape).2
      _ _ suffix current old feeWork currentCharge currentWork
    simpa only [Option.map_some,machineSamplePriceBudget,Nat.add_assoc] using paid

open Polynomial in
theorem machineSamplePriceBudget_eval (n width extra earlier : Polynomial ℕ) (x : ℕ) :
    (machineSamplePriceBudget n width extra earlier).eval x =
      machineSamplePriceBudget (n.eval x) (width.eval x) (extra.eval x) (earlier.eval x) := by
  simp only [machineSamplePriceBudget,MachineSamplePriceFold.budget_eval,MachineSamplePriceFold.selectionFee,
    BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem machineSamplePriceBudget_mono {n N width W extra E before limit : ℕ}
    (rows : n ≤ N) (fields : width ≤ W) (samples : extra ≤ E) (prior : before ≤ limit) :
    machineSamplePriceBudget n width extra before ≤ machineSamplePriceBudget N W E limit := by
  have price := MachineSamplePriceFold.budget_mono rows fields samples
  have cap := Nat.add_le_add prior (MachineSamplePriceFold.selectionFee_mono rows fields samples)
  have naturalFee : BinaryRawRational.budget (before+MachineSamplePriceFold.selectionFee n width extra) ≤
      BinaryRawRational.budget (limit+MachineSamplePriceFold.selectionFee N W E) := by
    unfold BinaryRawRational.budget
    gcongr
  unfold machineSamplePriceBudget
  exact Nat.add_le_add_right (Nat.add_le_add price (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right naturalFee 4))) 8

theorem runWithMachinePriceSums_paid {n B w : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (frameWidth : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (frameFields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B)
    (positive : 1≤w) (stored : ∀ i, StoredBounded (get D.costs i) w) :
    let before := runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape
    let after := runWithMachinePriceSums D w round draw extra confidence plan dispatch readback tape
    after.1.2 ≤ before.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
      after.2 ≤ before.2+
        streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B+
        machineSamplePriceBudget n w extra before.1.2 := by
  let restore : SampleFrameRestore n := restoreStreamedSampleFrames
  let growth := fun slots : ℕ => 5*slots+5
  let readFee := streamedSampleReadBudget n
  let prior := BinaryCutPriceSelection.cutScoreWithControl D.costs
  let score := AddressedMachineCutPrices.scoreWithWork D.costs w
  have valid (D H W B : ℕ) : SampleRestoreContract restore D H W B (growth D) (readFee D H W B) :=
    restoreStreamedSampleFrames_spec
  obtain ⟨oldExtra,_,oldExact⟩ := runWithRestoredSamplesUsing_refines restore growth readFee valid
    D prior round draw extra confidence plan dispatch readback tape accounted frameWidth frameFields
  obtain ⟨newExtra,newBound,newExact⟩ := runWithRestoredSamplesUsing_refines restore growth readFee valid
    D score round draw extra confidence plan dispatch readback tape accounted frameWidth frameFields
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let oldRef := referenceWithSamplePrices setup extra dispatch readback prior reference tape
  let newRef := referenceWithSamplePrices setup extra dispatch readback score reference tape
  have paid := referenceMachinePrices_paid D.costs setup extra dispatch readback reference tape positive stored
  change newRef.1.2 ≤ oldRef.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
    newRef.2 ≤ oldRef.2+machineSamplePriceBudget n w extra oldRef.1.2 at paid
  change runWithRestoredSamplesUsing restore D prior round draw extra confidence plan dispatch readback tape =
    (oldRef.1,oldRef.2+oldExtra) at oldExact
  change runWithRestoredSamplesUsing restore D score round draw extra confidence plan dispatch readback tape =
    (newRef.1,newRef.2+newExtra) at newExact
  have latest : newExtra ≤
      streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B := newBound
  simp only [runWithMachinePriceSums,runWithStreamedSampleRestoration,runWithRestoredSamples]
  change (runWithRestoredSamplesUsing restore D score round draw extra confidence plan dispatch readback tape).1.2 ≤
      (runWithRestoredSamplesUsing restore D prior round draw extra confidence plan dispatch readback tape).1.2+
        MachineSamplePriceFold.selectionFee n w extra ∧ _
  rw [newExact,oldExact]
  change newRef.1.2 ≤ oldRef.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
    newRef.2+newExtra ≤ oldRef.2+oldExtra+
      streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B+
      machineSamplePriceBudget n w extra oldRef.1.2
  exact ⟨paid.1,by have difference := paid.2; omega⟩

private theorem transportedSampleFee {A : Type} (actual reference prior : Read A × ℕ) {repair cap : ℕ}
    (restored : actual = (reference.1,reference.2+repair)) (same : prior.1 = reference.1)
    (paid : prior.1.2+prior.2 ≤ cap) : actual.1.2 ≤ cap := by
  rw [restored]
  change reference.1.2 ≤ cap
  rw [← same]
  exact (Nat.le_add_right _ _).trans paid

set_option maxHeartbeats 420000 in
private theorem streamedSampleFee_le {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (frameWidth : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits, (reference bits).1.2.size ≤ B)
    (frameFields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item → item.1.2.size ≤ B ∧ (reference bits).2.size ≤ B)
    (paid : let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
      r.1.2+r.2 ≤ B) :
    (runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape).1.2 ≤ B := by
  let actual := runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape
  let reference := runWithPlanFrameStackWork D round draw extra confidence plan dispatch readback tape
  let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback tape
  obtain ⟨repair,_,restored⟩ := runWithStreamedSampleRestoration_refines (B:=B) D round draw extra confidence
    plan dispatch readback tape accounted frameWidth frameFields
  have same : prior.1 = reference.1 :=
    (runWithPlanAddressedStackWork_refines (B:=B) D round draw extra confidence plan dispatch readback tape
      (fun _ _ _ _ _ _ found => accounted _ _ _ _ found) frameWidth).1
  exact transportedSampleFee actual reference prior (repair:=repair) restored same paid

set_option maxHeartbeats 850000 in
theorem runWithMachinePriceSums_paid_of_paid {n B w : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let r := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      r.1.2+r.2 ≤ B)
    (positive : 1 ≤ w) (stored : ∀ i, StoredBounded (get D.costs i) w) :
    let before := runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape
    let after := runWithMachinePriceSums D w round draw extra confidence plan dispatch readback tape
    after.1.2 ≤ before.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
      after.2 ≤ before.2+
        streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B+
        machineSamplePriceBudget n w extra B := by
  obtain ⟨width,fields⟩ := addressed_frame_widths_of_paid (B:=B) D round draw extra confidence plan dispatch readback
    accounted paid
  let before := runWithStreamedSampleRestoration D round draw extra confidence plan dispatch readback tape
  let after := runWithMachinePriceSums D w round draw extra confidence plan dispatch readback tape
  have beforePaid : before.1.2 ≤ B := streamedSampleFee_le D round draw extra confidence
    plan dispatch readback tape accounted width fields (paid tape)
  have result := runWithMachinePriceSums_paid (B:=B) (w:=w) D round draw extra confidence plan dispatch readback tape
    accounted width fields positive stored
  let restoration := streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B
  change after.1.2 ≤ before.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
    after.2 ≤ before.2+restoration+machineSamplePriceBudget n w extra before.1.2 at result
  have cap : machineSamplePriceBudget n w extra before.1.2 ≤ machineSamplePriceBudget n w extra B :=
    machineSamplePriceBudget_mono le_rfl le_rfl le_rfl beforePaid
  change after.1.2 ≤ before.1.2+MachineSamplePriceFold.selectionFee n w extra ∧
    after.2 ≤ before.2+restoration+machineSamplePriceBudget n w extra B
  exact ⟨result.1,result.2.trans (Nat.add_le_add_left cap (before.2+restoration))⟩

def scoredRestorationBudget {R : Type*} [Semiring R] (n rows width extra prior : R) : R :=
  MachineSamplePriceFold.selectionFee n width extra+
    streamedSampleRestorationBudget n rows (extra+1) prior+
    machineSamplePriceBudget n width extra prior

open Polynomial in
theorem scoredRestorationBudget_eval (n rows width extra prior : Polynomial ℕ) (size : ℕ) :
    (scoredRestorationBudget n rows width extra prior).eval size =
      scoredRestorationBudget (n.eval size) (rows.eval size) (width.eval size) (extra.eval size) (prior.eval size) := by
  simp only [scoredRestorationBudget,MachineSamplePriceFold.selectionFee_eval,streamedSampleRestorationBudget_eval,
    machineSamplePriceBudget_eval,eval_add,eval_one]

theorem scoredRestorationBudget_mono {n N rows R width W extra E prior P : ℕ}
    (dimension : n ≤ N) (rowCount : rows ≤ R) (fields : width ≤ W) (samples : extra ≤ E) (paid : prior ≤ P) :
    scoredRestorationBudget n rows width extra prior ≤ scoredRestorationBudget N R W E P := by
  unfold scoredRestorationBudget
  exact Nat.add_le_add (Nat.add_le_add (MachineSamplePriceFold.selectionFee_mono dimension fields samples)
    (streamedSampleRestorationBudget_mono dimension rowCount (Nat.add_le_add_right samples 1) paid))
    (machineSamplePriceBudget_mono dimension fields samples paid)

private def compareStoredPrices {A : Type} (width : ℕ) (first later : A×Fraction) : (A×Fraction)×ℕ :=
  let checked := InputRationalComparisonOutput.compare width first.2 later.2
  ((if checked.1.getD false then first else later),checked.2)

private def resumeOrderedSample {n : ℕ} (costs : Row n) (width : ℕ)
    (later : StackedSummary (Output n)) (saved : PendingSample (Output n)) : StackedSummary (Output n) :=
  let before := BinaryNaturalOperations.add saved.before later.1.2
  let fee := BinaryNaturalOperations.add before.1 4
  let updated := later.1.1.map fun (summary,tape) =>
    let price := AddressedMachineCutPrices.scoreWithWork costs width saved.first.1
    let first := (saved.first.1,price.1.1)
    let current : SampleSummary (Output n) := match summary with
      | none => ⟨(⟨first.1,first.2,0⟩,price.2+2),(saved.first.2,4)⟩
      | some previous =>
        let checked := compareStoredPrices (n*(width+1)+1) first (viewSummaryPrice previous)
        let total := BinaryNaturalOperations.add saved.first.2 previous.fees.1
        ⟨(⟨checked.1.1,checked.1.2,0⟩,price.2+previous.minimum.2+checked.2+8),
          (total.1,previous.fees.2+total.2+4)⟩
    (some current,tape)
  ((updated,fee.1),later.2+before.2+fee.2+8+saved.measured)

private def prependMachinePrice {A : Type} (width : ℕ) (score : A → Fraction) (first : A) :
    Option (A×Fraction) → A×Fraction
  | none => (first,score first)
  | some previous => (compareStoredPrices width (first,score first) previous).1

private theorem resumeOrdered_price_view {n : ℕ} (costs : Row n) (width : ℕ)
    (prior : StackedSummary (Output n)) (saved : PendingSample (Output n)) :
    viewStackedPrice (resumeOrderedSample costs width prior saved) =
      (viewStackedPrice prior).map fun (selected,tape) =>
        (some (prependMachinePrice (n*(width+1)+1)
          (fun cut => (AddressedMachineCutPrices.scoreWithWork costs width cut).1.1) saved.first.1 selected),tape) := by
  cases found : prior.1.1 with
  | none => simp only [viewStackedPrice,resumeOrderedSample,found,Option.map_none]
  | some row =>
    obtain ⟨selected,tape⟩ := row
    cases selected <;>
      simp only [viewStackedPrice,resumeOrderedSample,found,Option.map_some,Option.map_none,
        viewSummaryPrice,prependMachinePrice]

private def SamplePricesFit {n : ℕ} (width : ℕ) (view : SamplePriceView (Output n)) : Prop :=
  ∀ winner suffix, view = some (some winner,suffix) → StoredBounded winner.2 width

private theorem oneSamplePrice_fits {n width : ℕ} (winner : Output n×Fraction) (suffix : Bits)
    (fits : StoredBounded winner.2 width) : SamplePricesFit width (some (some winner,suffix)) := by
  intro selected tape equal
  have same := Option.some.inj (congrArg Prod.fst (Option.some.inj equal))
  rwa [← same]

private theorem addressedScore_fits {n width : ℕ} (costs : Row n) (cut : Output n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    StoredBounded (AddressedMachineCutPrices.scoreWithWork costs width cut).1.1 (n*(width+1)+1) := by
  rw [(AddressedMachineCutPrices.scoreWithWork_spec costs cut positive stored).1,
    BinaryCutPriceSelection.cutScore_control_value]
  exact (BinaryCutPriceSelection.cutScore_charge costs cut positive stored).1

private theorem orderedStep_agrees {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (next old : StackedSummary (Output n))
    (equal : viewStackedPrice next = viewStackedPrice old)
    (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice old)) (saved : PendingSample (Output n)) :
    viewStackedPrice (resumeOrderedSample costs width next saved) =
        viewStackedPrice (resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) old saved) ∧
      SamplePricesFit (n*(width+1)+1)
        (viewStackedPrice (resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) old saved)) := by
  let score := AddressedMachineCutPrices.scoreWithWork costs width
  let first := (saved.first.1,(score saved.first.1).1.1)
  have firstFits : StoredBounded first.2 (n*(width+1)+1) := addressedScore_fits costs saved.first.1 positive stored
  simp only [resumeOrdered_price_view,resumeSample_price_view,equal]
  cases oldView : viewStackedPrice old with
  | none =>
    simp only [Option.map_none,true_and,SamplePricesFit]
    intro winner suffix impossible
    contradiction
  | some oldResult =>
    obtain ⟨prior,suffix⟩ := oldResult
    cases prior with
    | none =>
      simp only [Option.map_some,prependMachinePrice,prependPrice,true_and]
      exact oneSamplePrice_fits first suffix firstFits
    | some prior =>
      have priorFits := fits prior suffix oldView
      have decision := (InputRationalComparisonOutput.compare_spec firstFits priorFits).1
      change (InputRationalComparisonOutput.compare (n*(width+1)+1) first.2 prior.2).1 =
        some (BinaryRational.le first.2 prior.2).1 at decision
      change some (some (compareStoredPrices (n*(width+1)+1) first prior).1,suffix) =
          some (some (if (BinaryRational.le first.2 prior.2).1 then first else prior),suffix) ∧
        SamplePricesFit (n*(width+1)+1)
          (some (some (if (BinaryRational.le first.2 prior.2).1 then first else prior),suffix))
      simp only [compareStoredPrices,decision,Option.getD_some,true_and]
      apply oneSamplePrice_fits
      split
      · exact firstFits
      · exact priorFits

private theorem orderedFold_agrees {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (frames : List (AddressedSampleFrameCodec.Frame n))
    (next old : StackedSummary (Output n)) (equal : viewStackedPrice next = viewStackedPrice old)
    (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice old)) :
    viewStackedPrice (frames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) next) =
      viewStackedPrice (frames.foldl (fun summary frame =>
        resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) summary (wordSample frame)) old) := by
  induction frames generalizing next old with
  | nil => exact equal
  | cons frame frames ih =>
    obtain ⟨same,paid⟩ := orderedStep_agrees costs positive stored next old equal fits (wordSample frame)
    exact ih _ _ same paid

private theorem descendSeed_shape {n : ℕ} (one : ArenaSample n) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (paid : ℕ) (done : SharedDescent n)
    (seen : descendSharedSamples one k index arena tape paid = some done) :
    ∃ suffix : Option Bits, done.stored.summary.1.1 = suffix.map (fun rest => (none,rest)) := by
  induction k generalizing index arena tape paid with
  | zero =>
    simp only [descendSharedSamples,Option.some.injEq] at seen
    subst done
    exact ⟨some tape,rfl⟩
  | succ k ih =>
    simp only [descendSharedSamples,Bind.bind] at seen
    cases called : one arena tape with
    | none => simp [called] at seen
    | some reached =>
      simp only [called,Option.bind_some] at seen
      cases response : reached.result.1.1 with
      | none =>
        simp only [response,Option.some.injEq] at seen
        subst done
        exact ⟨none,rfl⟩
      | some answer =>
        obtain ⟨first,rest⟩ := answer
        simp only [response] at seen
        let key := DirectNaturalView.encode index
        let frame := sampleWord ⟨first,reached.result.1.2,reached.result.2⟩
        let written := AddressedLiveSampleStore.save reached.arena key.1 frame rest
        change written.1.bind _ = some done at seen
        cases saved : written.1 with
        | none => simp [saved] at seen
        | some next =>
          rw [saved,Option.bind_some] at seen
          exact ih (index+1) next rest _ seen

private theorem descendPrices_fit {n : ℕ} (one : ArenaSample n) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (paid : ℕ) (done : SharedDescent n)
    (seen : descendSharedSamples one k index arena tape paid = some done) (width : ℕ) :
    SamplePricesFit width (viewStackedPrice done.stored.summary) := by
  obtain ⟨suffix,shape⟩ := descendSeed_shape one k index arena tape paid done seen
  cases suffix <;> simp [SamplePricesFit,viewStackedPrice,shape]

private theorem restoreOrder_agrees {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (count : ℕ) (cursor : Bits)
    (arena : AddressedLiveSampleStore.Arena) (seed : StackedSummary (Output n)) (paid : ℕ)
    (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice seed)) :
    restoredPriceView (restoreStreamedSampleFrames (fun summary frame =>
        resumeOrderedSample costs width summary (wordSample frame)) count cursor arena seed paid) =
      restoredPriceView (restoreStreamedSampleFrames (fun summary frame =>
        resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) summary (wordSample frame))
        count cursor arena seed paid) := by
  by_cases has : count=0
  · simp only [restoredPriceView,restoreStreamedSampleFrames,has,ite_true]
  · simp only [restoredPriceView,restoreStreamedSampleFrames,has,ite_false]
    cases found : (AddressedSavedFrameStream.readFrames n arena cursor []).1 with
    | none => simp only [Option.map_none]
    | some pair =>
      obtain ⟨frames,arena'⟩ := pair
      simp only [Option.map_some,Option.some.injEq]
      exact orderedFold_agrees costs positive stored frames seed seed rfl fits

private theorem savedPrices_from_restore {n : ℕ}
    (value : Read (StackedSummary (Output n)×AddressedLiveSampleStore.Arena)) :
    savedPriceView (value.1.bind fun (summary,arena) => some ⟨summary,arena,value.2⟩) = restoredPriceView value := by
  cases found : value.1 with
  | none => simp only [savedPriceView,restoredPriceView,found,Option.bind_none,Option.map_none]
  | some pair =>
    obtain ⟨summary,arena⟩ := pair
    simp only [savedPriceView,restoredPriceView,found,Option.bind_some,Option.map_some]

private theorem storeSharedSamples_priceView {n : ℕ} (restore : SampleFrameRestore n) (one : ArenaSample n)
    (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n))
    (count : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    savedPriceView (storeSharedSamplesUsing restore one step count arena tape) =
      (descendSharedSamples one count 0 arena tape 0).bind fun reached =>
        let cursor := DirectNaturalView.encode reached.next
        restoredPriceView (restore step reached.next cursor.1 reached.stored.arena reached.stored.summary
          (reached.stored.work+cursor.2)) := by
  unfold storeSharedSamplesUsing
  cases found : descendSharedSamples one count 0 arena tape 0 with
  | none => rfl
  | some reached =>
    simp only [Bind.bind,Option.bind_some]
    exact savedPrices_from_restore _

private theorem storeOrder_agrees {n width : ℕ} (one : ArenaSample n) (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (count : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    savedPriceView (storeSharedSamplesUsing restoreStreamedSampleFrames one
      (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) count arena tape) =
    savedPriceView (storeSharedSamplesBy restoreStreamedSampleFrames one
      (AddressedMachineCutPrices.scoreWithWork costs width) count arena tape) := by
  simp only [storeSharedSamplesBy,storeSharedSamples_priceView]
  apply Option.bind_congr
  intro reached found
  let cursor := DirectNaturalView.encode reached.next
  have fits := descendPrices_fit one count 0 arena tape 0 reached found (n*(width+1)+1)
  exact restoreOrder_agrees costs positive stored reached.next cursor.1 reached.stored.arena
    reached.stored.summary (reached.stored.work+cursor.2) fits

/-- Use the framed sum and the emitted comparison for each reached sample. -/
def runWithMachinePricesAndComparisons {n : ℕ} (D : BinaryFractionalGuesses.Input n) (width : ℕ)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) : Read (Result n) × ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  finishSharedStorage setup extra dispatch readback prepared.work
    (storeSharedSamplesUsing restoreStreamedSampleFrames one
      (fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)) prepared.samples prepared.arena tape)

theorem runWithMachinePricesAndComparisons_observe {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get D.costs i) width) :
    (runWithMachinePricesAndComparisons D width round draw extra confidence plan dispatch readback tape).1.1.map Result.observe =
      (runWithMachinePriceSums D width round draw extra confidence plan dispatch readback tape).1.1.map Result.observe := by
  simp only [runWithMachinePricesAndComparisons,runWithMachinePriceSums,runWithRestoredSamplesUsing,
    finishSharedStorage_price_view,storeOrder_agrees _ D.costs positive stored]

private def sampleSummaryWork {A : Type} (state : StackedSummary A) : ℕ :=
  (state.1.1.bind fun (selected,_) => selected.map fun summary => summary.minimum.2).getD 0

private def sampleComparisonBudget {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedMachineCutPrices.budget n width+InputRationalComparisonOutput.budget (n*(width+1)+1)+8

private theorem orderedSampleWork_le {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (prior : StackedSummary (Output n))
    (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice prior)) (saved : PendingSample (Output n)) :
    sampleSummaryWork (resumeOrderedSample costs width prior saved) ≤
      sampleSummaryWork prior+sampleComparisonBudget n width := by
  let head := AddressedMachineCutPrices.scoreWithWork costs width saved.first.1
  have headWork : head.2 ≤ AddressedMachineCutPrices.budget n width :=
    (AddressedMachineCutPrices.scoreWithWork_spec costs saved.first.1 positive stored).2.2
  cases reached : prior.1.1 with
  | none =>
    simp only [sampleSummaryWork,resumeOrderedSample,reached,Option.map_none,Option.bind_none,Option.getD_none,
      Nat.zero_add,Nat.zero_le]
  | some entry =>
    obtain ⟨selected,suffix⟩ := entry
    cases selected with
    | none =>
      simp only [sampleSummaryWork,resumeOrderedSample,reached,Option.map_some,Option.map_none,
        Option.bind_some,Option.getD_none,Option.getD_some,Nat.zero_add]
      change head.2+2 ≤ sampleComparisonBudget n width
      unfold sampleComparisonBudget
      omega
    | some previous =>
      have tailPrice : StoredBounded (viewSummaryPrice previous).2 (n*(width+1)+1) :=
        fits (viewSummaryPrice previous) suffix (by simp only [viewStackedPrice,reached,Option.map_some])
      have headPrice : StoredBounded head.1.1 (n*(width+1)+1) :=
        addressedScore_fits costs saved.first.1 positive stored
      have comparison := (InputRationalComparisonOutput.compare_spec headPrice tailPrice).2
      simp only [sampleSummaryWork,resumeOrderedSample,reached,Option.map_some,Option.bind_some,Option.getD_some]
      change head.2+previous.minimum.2+
          (InputRationalComparisonOutput.compare (n*(width+1)+1) head.1.1 (viewSummaryPrice previous).2).2+8 ≤
        previous.minimum.2+sampleComparisonBudget n width
      unfold sampleComparisonBudget
      omega

private theorem orderedFoldWork_le {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (frames : List (AddressedSampleFrameCodec.Frame n))
    (prior : StackedSummary (Output n)) (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice prior)) :
    sampleSummaryWork (frames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) prior) ≤
      sampleSummaryWork prior+frames.length*sampleComparisonBudget n width := by
  induction frames generalizing prior with
  | nil => simp only [List.foldl_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,le_rfl]
  | cons frame tail ih =>
    let next := resumeOrderedSample costs width prior (wordSample frame)
    obtain ⟨same,fields⟩ := orderedStep_agrees costs positive stored prior prior rfl fits (wordSample frame)
    have fitsNext : SamplePricesFit (n*(width+1)+1) (viewStackedPrice next) := by
      change SamplePricesFit (n*(width+1)+1)
        (viewStackedPrice (resumeOrderedSample costs width prior (wordSample frame)))
      rwa [same]
    have head : sampleSummaryWork next ≤ sampleSummaryWork prior+sampleComparisonBudget n width :=
      orderedSampleWork_le costs positive stored prior fits (wordSample frame)
    have later := ih next fitsNext
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ ≤ sampleSummaryWork prior+((tail.length*sampleComparisonBudget n width)+sampleComparisonBudget n width)
    exact later.trans (by change sampleSummaryWork next+_ ≤ _; omega)

private structure SampleRoundMeter where
  collected : ℕ
  measured : ℕ
  fees : Option (Option (ℕ×ℕ)×Bits)

private def roundMeter {A : Type} (state : StackedSummary A) : SampleRoundMeter :=
  ⟨state.1.2,state.2,state.1.1.map fun (summary,suffix) => (summary.map SampleSummary.fees,suffix)⟩

private def advanceRoundMeter {A : Type} (meter : SampleRoundMeter) (saved : PendingSample A) : SampleRoundMeter :=
  let before := BinaryNaturalOperations.add saved.before meter.collected
  let fee := BinaryNaturalOperations.add before.1 4
  let updated := meter.fees.map fun (prior,suffix) =>
    let fees : ℕ×ℕ := match prior with
      | none => (saved.first.2,4)
      | some previous =>
        let total := BinaryNaturalOperations.add saved.first.2 previous.1
        (total.1,previous.2+total.2+4)
    (some fees,suffix)
  ⟨fee.1,meter.measured+before.2+fee.2+8+saved.measured,updated⟩

private theorem resumeSample_roundMeter {A : Type} (score : A → (Fraction×ℕ)×ℕ)
    (prior : StackedSummary A) (saved : PendingSample A) :
    roundMeter (resumeSample score prior saved) = advanceRoundMeter (roundMeter prior) saved := by
  cases reached : prior.1.1 with
  | none => simp only [roundMeter,resumeSample,advanceRoundMeter,reached,Option.map_none]
  | some item =>
    obtain ⟨selected,suffix⟩ := item
    cases selected <;> simp only [roundMeter,resumeSample,advanceRoundMeter,pushSummary,reached,
      Option.map_none,Option.map_some]

private theorem resumeOrdered_roundMeter {n : ℕ} (costs : Row n) (width : ℕ)
    (prior : StackedSummary (Output n)) (saved : PendingSample (Output n)) :
    roundMeter (resumeOrderedSample costs width prior saved) = advanceRoundMeter (roundMeter prior) saved := by
  cases reached : prior.1.1 with
  | none => simp only [roundMeter,resumeOrderedSample,advanceRoundMeter,reached,Option.map_none]
  | some item =>
    obtain ⟨selected,suffix⟩ := item
    cases selected <;> simp only [roundMeter,resumeOrderedSample,advanceRoundMeter,reached,
      Option.map_none,Option.map_some]

private theorem orderedFold_roundMeter {n : ℕ} (costs : Row n) (width : ℕ)
    (frames : List (AddressedSampleFrameCodec.Frame n)) (next old : StackedSummary (Output n))
    (same : roundMeter next = roundMeter old) :
    roundMeter (frames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) next) =
      roundMeter (frames.foldl (fun summary frame =>
        resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) summary (wordSample frame)) old) := by
  induction frames generalizing next old with
  | nil => exact same
  | cons frame tail ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [resumeOrdered_roundMeter,resumeSample_roundMeter,same]

private def sampleSelectionFee {A : Type} (state : StackedSummary A) : ℕ :=
  (state.1.1.bind fun (selected,_) => selected.map fun summary => summary.minimum.1.charge).getD 0

private theorem resumeOrdered_fee {n : ℕ} (costs : Row n) (width : ℕ)
    (prior : StackedSummary (Output n)) (saved : PendingSample (Output n)) :
    sampleSelectionFee (resumeOrderedSample costs width prior saved) = 0 := by
  cases reached : prior.1.1 with
  | none => simp only [sampleSelectionFee,resumeOrderedSample,reached,Option.map_none,Option.bind_none,Option.getD_none]
  | some item =>
    obtain ⟨selected,suffix⟩ := item
    cases selected <;> simp only [sampleSelectionFee,resumeOrderedSample,reached,
      Option.map_some,Option.bind_some,Option.getD_some]

private def extraClosingWork {R : Type*} [Semiring R] (prior : R) : R :=
  2*(BinaryRawRational.budget prior+4)+8

private theorem normalizeClosingWork (next prior budget charge : ℕ)
    (paid : next ≤ prior+budget+2*(BinaryRawRational.budget (charge+0)+4)+8) :
    next ≤ prior+budget+extraClosingWork charge := by
  rw [Nat.add_zero,Nat.add_assoc (prior+budget)] at paid
  exact paid

private theorem closeSummaries_le {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback priceBudget : ℕ)
    (next old : Read (SampleSummary (Output n)×Bits)×ℕ)
    (collected : next.1.2 = old.1.2) (restored : next.2 = old.2)
    (fees : next.1.1.map (fun (summary,suffix) => (summary.fees.2,suffix)) =
      old.1.1.map (fun (summary,suffix) => (summary.fees.2,suffix)))
    (selection : (next.1.1.map fun value => value.1.minimum.1.charge).getD 0 = 0)
    (price : (next.1.1.map fun value => value.1.minimum.2).getD 0 ≤ priceBudget) :
    let before := streamResult setup extra dispatch readback old
    let after := streamResult setup extra dispatch readback next
    after.1.2 ≤ before.1.2 ∧ after.2 ≤ before.2+priceBudget+extraClosingWork before.1.2 := by
  obtain ⟨⟨nextFound,nextCollected⟩,nextWork⟩ := next
  obtain ⟨⟨oldFound,oldCollected⟩,oldWork⟩ := old
  change nextCollected = oldCollected at collected
  change nextWork = oldWork at restored
  subst nextCollected
  subst nextWork
  cases nextFound with
  | none =>
    cases oldFound with
    | none =>
      exact ⟨le_rfl,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
    | some prior => simp only [Option.map_none,Option.map_some,reduceCtorEq] at fees
  | some state =>
    obtain ⟨nextSummary,nextTail⟩ := state
    cases oldFound with
    | none => simp only [Option.map_none,Option.map_some,reduceCtorEq] at fees
    | some previous =>
      obtain ⟨oldSummary,oldTail⟩ := previous
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at fees
      obtain ⟨feeEq,tailEq⟩ := fees
      subst nextTail
      simp only [Option.map_some,Option.getD_some] at selection price
      have work := replaceSummary_paid setup extra dispatch readback oldCollected oldWork 0 priceBudget
        oldTail nextSummary oldSummary feeEq selection.le price
      let before := streamResult setup extra dispatch readback ((some (oldSummary,oldTail),oldCollected),oldWork)
      let after := streamResult setup extra dispatch readback ((some (nextSummary,oldTail),oldCollected),oldWork)
      change after.1.2 ≤ before.1.2 ∧ after.2 ≤ before.2+priceBudget+extraClosingWork before.1.2
      exact ⟨work.1,normalizeClosingWork after.2 before.2 priceBudget before.1.2 work.2⟩

private theorem closedFields_eq {A : Type} (next old : StackedSummary A)
    (same : roundMeter next = roundMeter old) :
    (closeSummaries next).1.1.map (fun (summary,suffix) => (summary.fees.2,suffix)) =
      (closeSummaries old).1.1.map (fun (summary,suffix) => (summary.fees.2,suffix)) := by
  have view := congrArg SampleRoundMeter.fees same
  have projection (state : StackedSummary A) :
      (closeSummaries state).1.1.map (fun (summary,suffix) => (summary.fees.2,suffix)) =
        (roundMeter state).fees.bind fun (selected,suffix) => selected.map fun fees => (fees.2,suffix) := by
    cases reached : state.1.1 with
    | none => simp only [closeSummaries,roundMeter,reached,Option.bind_none,Option.map_none]
    | some item =>
      obtain ⟨selected,suffix⟩ := item
      cases selected <;> simp only [closeSummaries,roundMeter,reached,Option.bind_some,Option.map_none,Option.map_some]
  rw [projection,projection,view]

private theorem closeSummaries_map {A C : Type} (state : StackedSummary A) (field : SampleSummary A → C) :
    (closeSummaries state).1.1.map (fun pair => field pair.1) =
      state.1.1.bind fun (selected,_) => selected.map field := by
  cases reached : state.1.1 with
  | none => simp only [closeSummaries,reached,Option.bind_none,Option.map_none]
  | some item =>
    obtain ⟨selected,suffix⟩ := item
    cases selected <;> simp only [closeSummaries,reached,Option.bind_some,Option.map_none,Option.map_some]

private theorem finishComparedSamples_paid {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback preparation priceBudget : ℕ) (next old : StoredLiveSamples n)
    (same : roundMeter next.summary = roundMeter old.summary) (restored : next.work = old.work)
    (selection : sampleSelectionFee next.summary = 0) (price : sampleSummaryWork next.summary ≤ priceBudget) :
    let before := finishSharedStorage setup extra dispatch readback preparation (some old)
    let after := finishSharedStorage setup extra dispatch readback preparation (some next)
    after.1.2 ≤ before.1.2 ∧ after.2 ≤ before.2+priceBudget+extraClosingWork before.1.2 := by
  have summary := closeSummaries_le setup extra dispatch readback priceBudget
    (closeSummaries next.summary) (closeSummaries old.summary)
    (congrArg SampleRoundMeter.collected same) (congrArg SampleRoundMeter.measured same)
    (closedFields_eq _ _ same)
    (by rw [closeSummaries_map next.summary (fun value => value.minimum.1.charge)]; exact selection)
    (by rw [closeSummaries_map next.summary (fun value => value.minimum.2)]; exact price)
  simp only [finishSharedStorage,restored]
  exact ⟨summary.1,by dsimp only at summary; omega⟩

private def RestoredWorkLE {n : ℕ} (cap : ℕ) : Option (StoredLiveSamples n) → Option (StoredLiveSamples n) → Prop
  | none,none => True
  | some next,some old =>
    roundMeter next.summary = roundMeter old.summary ∧ next.work = old.work ∧
      sampleSelectionFee next.summary = 0 ∧ sampleSummaryWork next.summary ≤ cap
  | _,_ => False

private theorem restoredWork_mono {n small large : ℕ} {next old : Option (StoredLiveSamples n)}
    (paid : RestoredWorkLE small next old) (allowance : small ≤ large) : RestoredWorkLE large next old := by
  cases next <;> cases old <;> try exact paid
  exact ⟨paid.1,paid.2.1,paid.2.2.1,paid.2.2.2.trans allowance⟩

private theorem restoredWork_bind {n cap : ℕ} {A : Type}
    (found : Option A) (next old : A → Option (StoredLiveSamples n))
    (each : ∀ item, found = some item → RestoredWorkLE cap (next item) (old item)) :
    RestoredWorkLE cap (found.bind next) (found.bind old) := by
  cases found with
  | none => trivial
  | some item => exact each item rfl

private def restoredSamples {n : ℕ} (restored : Read (StackedSummary (Output n)×AddressedLiveSampleStore.Arena)) :
    Option (StoredLiveSamples n) :=
  restored.1.bind fun (summary,arena) => some ⟨summary,arena,restored.2⟩

private theorem storeSharedSamplesUsing_eq {n : ℕ} (restore : SampleFrameRestore n) (one : ArenaSample n)
    (step : StackedSummary (Output n) → AddressedSampleFrameCodec.Frame n → StackedSummary (Output n))
    (count : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    storeSharedSamplesUsing restore one step count arena tape =
      (descendSharedSamples one count 0 arena tape 0).bind fun done =>
        let cursor := DirectNaturalView.encode done.next
        restoredSamples (restore step done.next cursor.1 done.stored.arena done.stored.summary
          (done.stored.work+cursor.2)) := rfl

private theorem orderedFold_fee {n : ℕ} (costs : Row n) (width : ℕ)
    (frames : List (AddressedSampleFrameCodec.Frame n)) (seed : StackedSummary (Output n))
    (fee : sampleSelectionFee seed = 0) :
    sampleSelectionFee (frames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) seed) = 0 := by
  induction frames generalizing seed with
  | nil => exact fee
  | cons item rest ih => exact ih _ (resumeOrdered_fee costs width seed (wordSample item))

private theorem restoreComparedSampleWork {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) (count : ℕ) (cursor : Bits)
    (arena : AddressedLiveSampleStore.Arena) (seed : StackedSummary (Output n)) (paid : ℕ)
    (fits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice seed)) (cursorCount : value cursor = count)
    (selection : sampleSelectionFee seed = 0) (price : sampleSummaryWork seed = 0) :
    RestoredWorkLE (count*sampleComparisonBudget n width)
      (restoredSamples (restoreStreamedSampleFrames (fun summary frame =>
        resumeOrderedSample costs width summary (wordSample frame)) count cursor arena seed paid))
      (restoredSamples (restoreStreamedSampleFrames (fun summary frame =>
        resumeSample (AddressedMachineCutPrices.scoreWithWork costs width) summary (wordSample frame))
        count cursor arena seed paid)) := by
  by_cases empty : count=0
  · simp only [restoreStreamedSampleFrames,empty,ite_true,restoredSamples,Option.bind_some,RestoredWorkLE,Nat.zero_mul]
    exact ⟨trivial,trivial,selection,price.le⟩
  · simp only [restoreStreamedSampleFrames,empty,ite_false,restoredSamples]
    cases found : (AddressedSavedFrameStream.readFrames n arena cursor []).1 with
    | none => simp only [Option.map_none,Option.bind_none,RestoredWorkLE]
    | some pair =>
      obtain ⟨frames,arena'⟩ := pair
      simp only [Option.map_some,Option.bind_some,RestoredWorkLE]
      have steps := (AddressedSavedFrameStream.readFrames_count found).trans cursorCount
      refine ⟨orderedFold_roundMeter costs width frames seed seed rfl,trivial,
        orderedFold_fee costs width frames seed selection,?_⟩
      simpa only [price,Nat.zero_add,steps] using orderedFoldWork_le costs positive stored frames seed fits

private theorem finishComparedStorage_paid {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback preparation priceBudget : ℕ) (next old : Option (StoredLiveSamples n))
    (paid : RestoredWorkLE priceBudget next old) :
    let before := finishSharedStorage setup extra dispatch readback preparation old
    let after := finishSharedStorage setup extra dispatch readback preparation next
    after.1.2 ≤ before.1.2 ∧ after.2 ≤ before.2+priceBudget+extraClosingWork before.1.2 := by
  cases next <;> cases old
  · simp only [finishSharedStorage,le_refl,true_and]
    unfold extraClosingWork
    omega
  · contradiction
  · contradiction
  · exact finishComparedSamples_paid setup extra dispatch readback preparation priceBudget _ _
      paid.1 paid.2.1 paid.2.2.1 paid.2.2.2

private theorem descendSeed_work {n : ℕ} (one : ArenaSample n) (k index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (paid : ℕ) (done : SharedDescent n)
    (seen : descendSharedSamples one k index arena tape paid = some done) :
    sampleSelectionFee done.stored.summary = 0 ∧ sampleSummaryWork done.stored.summary = 0 := by
  obtain ⟨tail,shape⟩ := descendSeed_shape one k index arena tape paid done seen
  cases tail <;> simp [sampleSelectionFee,sampleSummaryWork,shape]

private theorem storeComparedSamples_paid {n width : ℕ} (one : ArenaSample n) (costs : Row n)
    (positive : 1 ≤ width) (stored : ∀ i, StoredBounded (get costs i) width)
    (count : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    RestoredWorkLE (count*sampleComparisonBudget n width)
      (storeSharedSamplesUsing restoreStreamedSampleFrames one
        (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) count arena tape)
      (storeSharedSamplesBy restoreStreamedSampleFrames one
        (AddressedMachineCutPrices.scoreWithWork costs width) count arena tape) := by
  simp only [storeSharedSamplesBy,storeSharedSamplesUsing_eq]
  apply restoredWork_bind
  intro done seen
  let cursor := DirectNaturalView.encode done.next
  have cursorCount : value cursor.1 = done.next := by
    simp only [cursor,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have samples : done.next ≤ count := by
    simpa only [Nat.zero_add] using (descendSharedSamples_range one count 0 arena tape 0 done seen).2
  have counted := descendPrices_fit one count 0 arena tape 0 done seen (n*(width+1)+1)
  obtain ⟨selection,work⟩ := descendSeed_work one count 0 arena tape 0 done seen
  have restored := restoreComparedSampleWork costs positive stored done.next cursor.1 done.stored.arena
    done.stored.summary (done.stored.work+cursor.2) counted cursorCount selection work
  exact restoredWork_mono restored (Nat.mul_le_mul_right _ samples)

def machineSampleComparisonBudget {R : Type*} [Semiring R] (n width extra previous : R) : R :=
  (extra+1)*sampleComparisonBudget n width+extraClosingWork previous

open Polynomial in
theorem machineSampleComparisonBudget_eval (n width extra previous : Polynomial ℕ) (size : ℕ) :
    (machineSampleComparisonBudget n width extra previous).eval size =
      machineSampleComparisonBudget (n.eval size) (width.eval size) (extra.eval size) (previous.eval size) := by
  simp only [machineSampleComparisonBudget,sampleComparisonBudget,extraClosingWork,
    AddressedMachineCutPrices.budget_eval,InputRationalComparisonOutput.budget_eval,
    BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem runWithMachinePricesAndComparisons_paid {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get D.costs i) width) :
    let before := runWithMachinePriceSums D width round draw extra confidence plan dispatch readback tape
    let after := runWithMachinePricesAndComparisons D width round draw extra confidence plan dispatch readback tape
    after.1.2 ≤ before.1.2 ∧ after.2 ≤ before.2+machineSampleComparisonBudget n width extra before.1.2 := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let one := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan prepared.samples
  let before := storeSharedSamplesBy restoreStreamedSampleFrames one (AddressedMachineCutPrices.scoreWithWork D.costs width)
    prepared.samples prepared.arena tape
  let after := storeSharedSamplesUsing restoreStreamedSampleFrames one
    (fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)) prepared.samples prepared.arena tape
  have actual := storeComparedSamples_paid one D.costs positive stored prepared.samples prepared.arena tape
  obtain ⟨_,count,_⟩ := prepareSharedStorage_spec plan extra
  have steps : prepared.samples = extra+1 := count
  have paid : RestoredWorkLE ((extra+1)*sampleComparisonBudget n width) after before := by
    change RestoredWorkLE (prepared.samples*sampleComparisonBudget n width) after before at actual
    simpa only [steps] using actual
  simpa only [runWithMachinePricesAndComparisons,runWithMachinePriceSums,runWithRestoredSamplesUsing,
    machineSampleComparisonBudget,Nat.add_assoc] using finishComparedStorage_paid setup extra dispatch readback prepared.work
      ((extra+1)*sampleComparisonBudget n width) after before paid

private theorem sampleComparisonBudget_mono {n N width W : ℕ} (rows : n ≤ N) (fields : width ≤ W) :
    sampleComparisonBudget n width ≤ sampleComparisonBudget N W := by
  have widths : n*(width+1)+1 ≤ N*(W+1)+1 := by gcongr
  have comparison : InputRationalComparisonOutput.budget (n*(width+1)+1) ≤
      InputRationalComparisonOutput.budget (N*(W+1)+1) := by
    unfold InputRationalComparisonOutput.budget InputRationalComparisonOutput.fuelBudget
      InputRationalRowComparison.preparationBudget
    dsimp only
    gcongr
  unfold sampleComparisonBudget
  exact Nat.add_le_add_right (Nat.add_le_add (AddressedMachineCutPrices.budget_mono rows fields) comparison) 8

theorem machineSampleComparisonBudget_mono {n N width W extra E old prior : ℕ}
    (rows : n ≤ N) (fields : width ≤ W) (samples : extra ≤ E) (fees : old ≤ prior) :
    machineSampleComparisonBudget n width extra old ≤ machineSampleComparisonBudget N W E prior := by
  have closing : extraClosingWork old ≤ extraClosingWork prior := by
    unfold extraClosingWork BinaryRawRational.budget
    gcongr
  unfold machineSampleComparisonBudget
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right samples 1)
    (sampleComparisonBudget_mono rows fields)) closing

/-- Use the framed rational programs both for covered rows and for restored samples. -/
def runWithMachineCoverRowsAndComparisons {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (get D.costs i) width) : Read (Result n)×ℕ :=
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let one : ArenaSample n := fun arena bits =>
    PaidVertexSampling.fromPlanWithMachineRowsInArena D setup.costs round setup.trials plan prepared.samples
      arena bits positive fields
  finishSharedStorage setup extra dispatch readback prepared.work
    (storeSharedSamplesUsing restoreStreamedSampleFrames one
      (fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)) prepared.samples prepared.arena tape)

private def sampleDescentView {A : Type} (state : StackedSummary A×List (PendingSample A)) :
    SamplePriceView A×List A :=
  (viewStackedPrice state.1,state.2.map fun sample => sample.first.1)

private theorem descendSamples_view {n : ℕ} (next old : Bits → Read ((Output n×ℕ)×Bits)×ℕ)
    (same : ∀ bits, PaidVertexSampling.planView (next bits) = PaidVertexSampling.planView (old bits))
    (count : ℕ) (tape : Bits) (newStack oldStack : List (PendingSample (Output n)))
    (stack : newStack.map (fun sample => sample.first.1) = oldStack.map (fun sample => sample.first.1)) :
    sampleDescentView (descendSamples next count tape newStack) =
      sampleDescentView (descendSamples old count tape oldStack) := by
  induction count generalizing tape newStack oldStack with
  | zero => exact congrArg (fun pending => (some (none,tape),pending)) stack
  | succ k ih =>
    have found := same tape
    cases reached : (next tape).1.1 with
    | none =>
      cases previous : (old tape).1.1 with
      | none =>
        simp only [descendSamples,reached,previous,sampleDescentView,viewStackedPrice,Option.map_none,stack]
      | some value =>
        simp only [PaidVertexSampling.planView,reached,previous,Option.map_none,Option.map_some,reduceCtorEq] at found
    | some answer =>
      cases previous : (old tape).1.1 with
      | none =>
        simp only [PaidVertexSampling.planView,reached,previous,Option.map_none,Option.map_some,reduceCtorEq] at found
      | some reply =>
        obtain ⟨⟨output,fee⟩,suffix⟩ := answer
        obtain ⟨⟨before,oldFee⟩,rest⟩ := reply
        simp only [PaidVertexSampling.planView,reached,previous,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
        obtain ⟨outputEq,tapeEq⟩ := found
        subst before
        subst rest
        simp only [descendSamples,reached,previous]
        apply ih
        simp only [List.map_cons,stack]

private theorem orderedFold_view {n : ℕ} (costs : Row n) (width : ℕ)
    (newFrames oldFrames : List (AddressedSampleFrameCodec.Frame n))
    (masks : newFrames.map (·.output) = oldFrames.map (·.output))
    (newSeed oldSeed : StackedSummary (Output n)) (same : viewStackedPrice newSeed = viewStackedPrice oldSeed) :
    viewStackedPrice (newFrames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) newSeed) =
      viewStackedPrice (oldFrames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) oldSeed) := by
  induction newFrames generalizing oldFrames newSeed oldSeed with
  | nil =>
    cases oldFrames with
    | nil => exact same
    | cons frame rest => simp only [List.map_nil,List.map_cons,reduceCtorEq] at masks
  | cons head tail ih =>
    cases oldFrames with
    | nil => simp only [List.map_cons,List.map_nil,List.cons_ne_nil] at masks
    | cons other rest =>
      simp only [List.map_cons,List.cons.injEq] at masks
      simp only [List.foldl_cons]
      apply ih rest masks.2
      simp only [resumeOrdered_price_view,same,wordSample,masks.1]

private theorem compareSampleSummaries_view {n : ℕ} (costs : Row n) (width count : ℕ)
    (next old : Bits → Read ((Output n×ℕ)×Bits)×ℕ) (tape : Bits)
    (same : ∀ bits, PaidVertexSampling.planView (next bits) = PaidVertexSampling.planView (old bits)) :
    let close := fun summary frame => resumeOrderedSample costs width summary (wordSample frame)
    let after := descendSamples next count tape []
    let before := descendSamples old count tape []
    viewStackedPrice ((after.2.map sampleWord).foldl close after.1) =
      viewStackedPrice ((before.2.map sampleWord).foldl close before.1) := by
  have view := descendSamples_view next old same count tape [] [] rfl
  have frames := congrArg Prod.snd view
  apply orderedFold_view costs width
  · simpa only [sampleDescentView,List.map_map,Function.comp_def,sampleWord] using frames
  · exact congrArg Prod.fst view

theorem runWithMachineCoverRowsAndComparisons_observe {n width B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (get D.costs i) width)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (frameWidth : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      ∀ bits, (PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan bits).1.2.size ≤ B)
    (beforeFields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
      ∀ bits item, (reference bits).1.1 = some item →
        item.1.2.size ≤ B ∧ (reference bits).1.2.size ≤ B ∧ (reference bits).2.size ≤ B)
    (afterFields : let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
      let reference bits := PaidVertexSampling.fromPlanWithMachineRows D setup.costs round setup.trials plan bits positive fields
      ∀ bits item, (reference bits).1.1 = some item →
        item.1.2.size ≤ B ∧ (reference bits).1.2.size ≤ B ∧ (reference bits).2.size ≤ B) :
    (runWithMachineCoverRowsAndComparisons D round draw extra confidence plan dispatch readback tape positive fields).1.1.map
        Result.observe =
      (runWithMachinePricesAndComparisons D width round draw extra confidence plan dispatch readback tape).1.1.map Result.observe := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  let old := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let next bits := PaidVertexSampling.fromPlanWithMachineRows D setup.costs round setup.trials plan bits positive fields
  let oldAt : ℕ → ArenaSample n := PaidVertexSampling.fromPlanInArena D setup.costs round setup.trials plan
  let nextAt : ℕ → ArenaSample n := fun index arena bits =>
    PaidVertexSampling.fromPlanWithMachineRowsInArena D setup.costs round setup.trials plan index arena bits positive fields
  have oldReady : RowsInArena rows B oldAt old := by
    intro C H W index arena logical bits represented extent range indices heap words
    exact PaidVertexSampling.fromPlanInArena_spec D setup.costs round setup.trials plan index arena logical bits
      (fun _ _ _ _ _ _ reached => accounted _ _ _ _ reached) (frameWidth bits) represented extent range indices heap words
  have newReady : RowsInArena rows B nextAt next := by
    intro C H W index arena logical bits represented extent range indices heap words
    exact PaidVertexSampling.fromPlanWithMachineRowsInArena_spec D setup.costs round setup.trials plan index arena logical bits
      positive fields (fun _ _ _ _ _ _ reached => accounted _ _ _ _ reached) (frameWidth bits)
      represented extent range indices heap words
  let step := fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)
  let growth := fun slots : ℕ => 5*slots+5
  have valid : ∀ C H W F, SampleRestoreContract (n:=n) restoreStreamedSampleFrames C H W F
      (growth C) (streamedSampleReadBudget n C H W F) := fun _ _ _ _ => restoreStreamedSampleFrames_spec
  obtain ⟨before,beforeRun,beforeFold,_⟩ := preparedSharedSamples_spec restoreStreamedSampleFrames growth
    (streamedSampleReadBudget n) valid plan extra oldAt old oldReady beforeFields step tape
  obtain ⟨after,afterRun,afterFold,_⟩ := preparedSharedSamples_spec restoreStreamedSampleFrames growth
    (streamedSampleReadBudget n) valid plan extra nextAt next newReady afterFields step tape
  have compared : viewStackedPrice after.summary = viewStackedPrice before.summary := by
    rw [afterFold,beforeFold]
    exact compareSampleSummaries_view D.costs width (extra+1) next old tape fun bits =>
      (PaidVertexSampling.fromPlanWithMachineRows_refines D setup.costs round setup.trials plan bits positive fields
        (fun _ _ _ _ _ _ reached => accounted _ _ _ _ reached)).1
  change ((finishSharedStorage setup extra dispatch readback prepared.work
      (storeSharedSamplesUsing restoreStreamedSampleFrames (nextAt prepared.samples) step prepared.samples prepared.arena tape)).1.1.map
        Result.observe) =
    ((finishSharedStorage setup extra dispatch readback prepared.work
      (storeSharedSamplesUsing restoreStreamedSampleFrames (oldAt prepared.samples) step prepared.samples prepared.arena tape)).1.1.map
        Result.observe)
  rw [beforeRun,afterRun]
  simp only [finishSharedStorage_price_view,savedPriceView,Option.map_some,compared]

private theorem firstPlanFees_of_addressed_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      run.1.2+run.2 ≤ B) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
    ∀ bits, (reference bits).1.2 ≤ B ∧ PaidVertexSampling.planSelectionFee (reference bits) ≤ B ∧ (reference bits).2 ≤ B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let reference := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let addressed := PaidVertexSampling.fromPlanWithAddressedStack D setup.costs round setup.trials plan
  dsimp only
  intro bits
  change (reference bits).1.2 ≤ B ∧ PaidVertexSampling.planSelectionFee (reference bits) ≤ B ∧ (reference bits).2 ≤ B
  obtain ⟨work,_,compared⟩ := PaidVertexSampling.fromPlanWithAddressedStack_refines
    D setup.costs round setup.trials plan bits (fun _ _ _ _ _ _ seen => accounted _ _ _ _ seen)
  have recorded : addressed bits = ((reference bits).1,(reference bits).2+work) := compared
  have same : (addressed bits).1 = (reference bits).1 := by rw [recorded]
  have measure : (reference bits).2 ≤ (addressed bits).2 := by
    rw [recorded]
    exact Nat.le_add_right _ _
  let total := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
  obtain ⟨fees,earlier⟩ := firstAddressedSample_paid D round draw extra confidence plan dispatch readback bits
  change (addressed bits).1.2 ≤ total.1.2 at fees
  change (addressed bits).2 ≤ total.2 at earlier
  have totalPaid : total.1.2+total.2 ≤ B := paid bits
  have feeCap : (reference bits).1.2 ≤ B := by
    rw [← same]
    exact fees.trans ((Nat.le_add_right _ _).trans totalPaid)
  have measuredCap : (reference bits).2 ≤ B :=
    measure.trans (earlier.trans ((Nat.le_add_left _ _).trans totalPaid))
  refine ⟨feeCap,?_,measuredCap⟩
  cases found : (reference bits).1.1 with
  | none => simp only [PaidVertexSampling.planSelectionFee,found,Option.map_none,Option.getD_none,Nat.zero_le]
  | some item =>
    have original : (reference bits).1 = PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan bits := by
      simp only [reference,PaidVertexSampling.fromPlanWithFrameStack_reference,PaidVertexSampling.fromPlanWithSelectionWork_reference]
    have seen : (PaidVertexSampling.fromPlanWith D setup.costs round setup.trials plan bits).1 = some item :=
      (congrArg Prod.fst original).symm.trans found
    have selected := PaidVertexSampling.fromPlan_result_paid D setup.costs round setup.trials
      (accounted setup.trials) plan bits seen
    rw [← original] at selected
    simp only [PaidVertexSampling.planSelectionFee,found,Option.map_some,Option.getD_some]
    exact selected.trans feeCap

private theorem widthFromPlanFees {n B : ℕ} {reference : Read ((Output n×ℕ)×Bits)×ℕ}
    (fees : reference.1.2 ≤ B ∧ PaidVertexSampling.planSelectionFee reference ≤ B ∧ reference.2 ≤ B) :
    ∀ item, reference.1.1 = some item → item.1.2.size ≤ B ∧ reference.1.2.size ≤ B ∧ reference.2.size ≤ B := by
  intro item seen
  have selected := fees.2.1
  simp only [PaidVertexSampling.planSelectionFee,seen,Option.map_some,Option.getD_some] at selected
  exact ⟨(BinaryNaturalOperations.size_le_self _).trans selected,
    (BinaryNaturalOperations.size_le_self _).trans fees.1,(BinaryNaturalOperations.size_le_self _).trans fees.2.2⟩

def coverRowFieldsBudget {R : Type*} [Semiring R] (n width rows previous : R) : R :=
  previous+PaidVertexSampling.machineRowPlanBudget n width rows (previous+previous)

private theorem machineRowSampleFees_of_paid {n width B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (plan : PhysicalCoverReader.Plan n)
    (dispatch readback : ℕ) (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      run.1.2+run.2 ≤ B) :
    let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
    let reference bits := PaidVertexSampling.fromPlanWithMachineRows D setup.costs round setup.trials plan bits positive fields
    let cap := coverRowFieldsBudget n width (ChargedPhysicalVertexSolver.rowsCount plan) B
    ∀ bits, (reference bits).1.2 ≤ B ∧ PaidVertexSampling.planSelectionFee (reference bits) ≤ B ∧ (reference bits).2 ≤ cap := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let before := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let after bits := PaidVertexSampling.fromPlanWithMachineRows D setup.costs round setup.trials plan bits positive fields
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  dsimp only
  intro bits
  obtain ⟨oldFee,oldSelected,oldWork⟩ := firstPlanFees_of_addressed_paid D round draw extra confidence plan
    dispatch readback accounted paid bits
  obtain ⟨_,fee,selected,work⟩ := PaidVertexSampling.fromPlanWithMachineRows_refines
    D setup.costs round setup.trials plan bits positive fields (fun _ _ _ _ _ _ seen => accounted _ _ _ _ seen)
  change (before bits).1.2 ≤ B at oldFee
  change PaidVertexSampling.planSelectionFee (before bits) ≤ B at oldSelected
  have size := Nat.add_le_add oldFee oldSelected
  have overhead := PaidVertexSampling.machineRowPlanBudget_mono
    (le_rfl : n ≤ n) (le_rfl : width ≤ width) (le_rfl : rows ≤ rows) size
  exact ⟨fee.trans oldFee,selected.trans oldSelected,work.trans (Nat.add_le_add oldWork overhead)⟩

theorem runWithMachineCoverRowsAndComparisons_observe_of_paid {n width B : ℕ}
    (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ)
    (plan : PhysicalCoverReader.Plan n) (dispatch readback : ℕ) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      run.1.2+run.2 ≤ B) :
    (runWithMachineCoverRowsAndComparisons D round draw extra confidence plan dispatch readback tape positive fields).1.1.map
        Result.observe =
      (runWithMachinePricesAndComparisons D width round draw extra confidence plan dispatch readback tape).1.1.map Result.observe := by
  let cap := coverRowFieldsBudget n width (ChargedPhysicalVertexSolver.rowsCount plan) B
  have larger : B ≤ cap := Nat.le_add_right _ _
  have before := firstPlanFees_of_addressed_paid D round draw extra confidence plan dispatch readback accounted paid
  have after := machineRowSampleFees_of_paid D round draw extra confidence plan dispatch readback
    positive fields accounted paid
  apply runWithMachineCoverRowsAndComparisons_observe (B:=cap) D round draw extra confidence plan dispatch readback tape
    positive fields accounted
  · dsimp only
    intro bits
    exact (BinaryNaturalOperations.size_le_self _).trans ((before bits).1.trans larger)
  · dsimp only
    intro bits
    exact widthFromPlanFees ⟨(before bits).1.trans larger,(before bits).2.1.trans larger,(before bits).2.2.trans larger⟩
  · dsimp only
    intro bits
    exact widthFromPlanFees ⟨(after bits).1.trans larger,(after bits).2.1.trans larger,(after bits).2.2⟩

private def storedRoundFees (meter : SampleRoundMeter) : ℕ×ℕ :=
  (meter.fees.bind Prod.fst).getD (0,0)

private def storedRoundWork (meter : SampleRoundMeter) : ℕ :=
  meter.measured+(storedRoundFees meter).2

private def PendingFeesFit {A : Type} (cap : ℕ) (saved : PendingSample A) : Prop :=
  saved.before ≤ cap ∧ saved.first.2 ≤ cap ∧ saved.measured ≤ cap

private def sampleRoundAllowance {R : Type*} [Semiring R] (cap limit : R) : R :=
  cap+3*(BinaryRawRational.budget limit+4)+12

private theorem advanceRoundMeter_fits {A : Type} {cap running limit : ℕ}
    (meter : SampleRoundMeter) (saved : PendingSample A) (frameFit : PendingFeesFit cap saved)
    (collected : meter.collected ≤ running) (selected : (storedRoundFees meter).1 ≤ running)
    (room : running+cap+4 ≤ limit) :
    let after := advanceRoundMeter meter saved
    after.collected ≤ running+cap+4 ∧ (storedRoundFees after).1 ≤ running+cap+4 ∧
      storedRoundWork after ≤ storedRoundWork meter+sampleRoundAllowance cap limit := by
  obtain ⟨beforeFit,feeFit,measuredFit⟩ := frameFit
  unfold advanceRoundMeter
  dsimp only
  generalize accumEq : BinaryNaturalOperations.add saved.before meter.collected = accumulated
  generalize feeEq : BinaryNaturalOperations.add accumulated.1 4 = charged
  have accumulation : accumulated.1 = saved.before+meter.collected := by
    rw [← accumEq,BinaryNaturalOperations.add_value]
  have chargeValue : charged.1 = accumulated.1+4 := by
    rw [← feeEq,BinaryNaturalOperations.add_value]
  have feeBound : charged.1 ≤ running+cap+4 := by
    rw [chargeValue,accumulation]
    omega
  have aWidth : saved.before.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have bWidth : meter.collected.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have cWidth : accumulated.1.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by rw [accumulation]; omega)
  have dWidth : (4 : ℕ).size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have first : accumulated.2 ≤ BinaryRawRational.budget limit+4 := by
    rw [← accumEq]
    exact BinaryNaturalOperations.add_paid aWidth bWidth
  have next : charged.2 ≤ BinaryRawRational.budget limit+4 := by
    rw [← feeEq]
    exact BinaryNaturalOperations.add_paid cWidth dWidth
  refine ⟨feeBound,?_⟩
  cases found : meter.fees with
  | none =>
    simp only [storedRoundFees,storedRoundWork,found,Option.map_none,Option.bind_none,Option.getD_none,Nat.add_zero]
    unfold sampleRoundAllowance
    exact ⟨Nat.zero_le _,by omega⟩
  | some packet =>
    obtain ⟨prior,suffix⟩ := packet
    cases prior with
    | none =>
      simp only [storedRoundFees,storedRoundWork,found,Option.map_some,Option.bind_some,Option.getD_some,
        Option.getD_none,Nat.add_zero]
      unfold sampleRoundAllowance
      exact ⟨by omega,by omega⟩
    | some previous =>
      have capPrior : previous.1 ≤ running := by
        simpa only [storedRoundFees,found,Option.bind_some,Option.getD_some] using selected
      have feeWidth : saved.first.2.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have priorWidth : previous.1.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      simp only [storedRoundFees,storedRoundWork,found,Option.map_some,Option.bind_some,Option.getD_some]
      generalize aggregateEq : BinaryNaturalOperations.add saved.first.2 previous.1 = added
      have addition : added.1 = saved.first.2+previous.1 := by
        rw [← aggregateEq,BinaryNaturalOperations.add_value]
      have work : added.2 ≤ BinaryRawRational.budget limit+4 := by
        rw [← aggregateEq]
        exact BinaryNaturalOperations.add_paid feeWidth priorWidth
      rw [addition]
      unfold sampleRoundAllowance
      exact ⟨by omega,by omega⟩

private theorem orderedFoldRoundMeter_fits {n cap initial limit : ℕ} (costs : Row n) (width : ℕ)
    (frames : List (AddressedSampleFrameCodec.Frame n)) (state : StackedSummary (Output n))
    (fields : ∀ frame ∈ frames, PendingFeesFit cap (wordSample frame))
    (fees : (roundMeter state).collected ≤ initial) (selection : (storedRoundFees (roundMeter state)).1 ≤ initial)
    (room : initial+frames.length*(cap+4) ≤ limit) :
    let after := frames.foldl (fun summary frame => resumeOrderedSample costs width summary (wordSample frame)) state
    (roundMeter after).collected ≤ initial+frames.length*(cap+4) ∧
      (storedRoundFees (roundMeter after)).1 ≤ initial+frames.length*(cap+4) ∧
      storedRoundWork (roundMeter after) ≤
        storedRoundWork (roundMeter state)+frames.length*sampleRoundAllowance cap limit := by
  induction frames generalizing state initial with
  | nil =>
    simpa only [List.foldl_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      (show (roundMeter state).collected ≤ initial ∧ (storedRoundFees (roundMeter state)).1 ≤ initial ∧
        storedRoundWork (roundMeter state) ≤ storedRoundWork (roundMeter state) from ⟨fees,selection,le_rfl⟩)
  | cons frame rest ih =>
    let next := resumeOrderedSample costs width state (wordSample frame)
    let updated := initial+cap+4
    have full : updated+rest.length*(cap+4) ≤ limit := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at room
      dsimp only [updated]
      omega
    have oneFit : updated ≤ limit := (Nat.le_add_right _ _).trans full
    have one := advanceRoundMeter_fits (roundMeter state) (wordSample frame) (fields frame (List.mem_cons_self))
      fees selection oneFit
    have nextSame := resumeOrdered_roundMeter costs width state (wordSample frame)
    have oneBound : (roundMeter next).collected ≤ updated ∧ (storedRoundFees (roundMeter next)).1 ≤ updated ∧
        storedRoundWork (roundMeter next) ≤ storedRoundWork (roundMeter state)+sampleRoundAllowance cap limit := by
      rw [show roundMeter next = _ from nextSame]
      exact one
    have tail := ih next (initial:=updated) (fun member inside => fields member (List.mem_cons_of_mem _ inside))
      oneBound.1 oneBound.2.1 full
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change (roundMeter (rest.foldl _ next)).collected ≤ _ ∧
      (storedRoundFees (roundMeter (rest.foldl _ next))).1 ≤ _ ∧ storedRoundWork (roundMeter (rest.foldl _ next)) ≤ _
    obtain ⟨tailFees,tailSelection,tailWork⟩ := tail
    obtain ⟨_,_,headWork⟩ := oneBound
    dsimp only [updated] at tailFees tailSelection
    exact ⟨by omega,by omega,by omega⟩

private def sampleSeedWork {R : Type*} [Semiring R] (cap : R) : R :=
  cap+BinaryRawRational.budget (cap+4)+9

private theorem descendSampleFee_bounds {n cap : ℕ} (one : Bits → Read ((Output n×ℕ)×Bits)×ℕ)
    (funds : ∀ bits, (one bits).1.2 ≤ cap ∧ PaidVertexSampling.planSelectionFee (one bits) ≤ cap ∧ (one bits).2 ≤ cap)
    (count : ℕ) (tape : Bits) (stack : List (PendingSample (Output n)))
    (fits : ∀ sample ∈ stack, PendingFeesFit cap sample) :
    let done := descendSamples one count tape stack
    (∃ suffix : Option Bits, done.1.1.1 = suffix.map (fun tail => (none,tail))) ∧
      done.1.1.2 ≤ cap+5 ∧ done.1.2 ≤ sampleSeedWork cap ∧
      ∀ sample ∈ done.2, PendingFeesFit cap sample := by
  induction count generalizing tape stack with
  | zero =>
    refine ⟨⟨some tape,rfl⟩,?_,?_,fits⟩
    · change 1 ≤ cap+5
      omega
    · change 1 ≤ sampleSeedWork cap
      unfold sampleSeedWork
      omega
  | succ k ih =>
    obtain ⟨collection,fee,measured⟩ := funds tape
    cases reached : (one tape).1.1 with
    | none =>
      simp only [descendSamples,reached]
      refine ⟨⟨none,rfl⟩,?_,?_,fits⟩
      · rw [BinaryNaturalOperations.add_value]
        omega
      · have part : (one tape).1.2.size ≤ cap+4 :=
          (BinaryNaturalOperations.size_le_self _).trans (collection.trans (Nat.le_add_right _ _))
        have more : (4 : ℕ).size ≤ cap+4 :=
          (BinaryNaturalOperations.size_le_self _).trans (Nat.le_add_left _ _)
        have added := BinaryNaturalOperations.add_paid part more
        unfold sampleSeedWork
        omega
    | some item =>
      obtain ⟨first,rest⟩ := item
      simp only [PaidVertexSampling.planSelectionFee,reached,Option.map_some,Option.getD_some] at fee
      simp only [descendSamples,reached]
      apply ih
      intro saved present
      rcases List.mem_cons.mp present with equal | later
      · subst saved
        exact ⟨collection,fee,measured⟩
      · exact fits saved later

private theorem finalSampleAdditions_bound (setup collected chosen limit : ℕ)
    (within : setup+collected+chosen ≤ limit) :
    let result := BinaryNaturalOperations.add collected chosen
    let total := BinaryNaturalOperations.add setup result.1
    total.1 ≤ limit ∧ result.2+total.2 ≤ 2*(BinaryRawRational.budget limit+4) := by
  let one := BinaryNaturalOperations.add collected chosen
  let two := BinaryNaturalOperations.add setup one.1
  have subtotal : one.1 = collected+chosen := BinaryNaturalOperations.add_value ..
  have total : two.1 = setup+one.1 := BinaryNaturalOperations.add_value ..
  have a : collected.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have b : chosen.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have c : setup.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by omega)
  have d : one.1.size ≤ limit := (BinaryNaturalOperations.size_le_self _).trans (by rw [subtotal]; omega)
  have first : one.2 ≤ BinaryRawRational.budget limit+4 := BinaryNaturalOperations.add_paid a b
  have next : two.2 ≤ BinaryRawRational.budget limit+4 := BinaryNaturalOperations.add_paid c d
  change two.1 ≤ limit ∧ one.2+two.2 ≤ _
  exact ⟨by rw [total,subtotal]; omega,by omega⟩

private def meteredSummaryChoice {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback : ℕ) (summary : Option (SampleSummary (Output n)×Bits)) : Read (Result n)×ℕ :=
  match summary with
  | none => (Read.failure,0)
  | some (entry,rest) =>
    (finishCalculated extra setup.paid dispatch readback entry.fees.1 rest entry.minimum.1,
      entry.minimum.2+entry.fees.2)

private theorem streamResult_counters {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback : ℕ) (all : Read (SampleSummary (Output n)×Bits)×ℕ) :
    let choice := meteredSummaryChoice setup extra dispatch readback all.1.1
    let one := BinaryNaturalOperations.add all.1.2 choice.1.2
    let two := BinaryNaturalOperations.add setup.paid one.1
    (streamResult setup extra dispatch readback all).1.2 = two.1 ∧
      (streamResult setup extra dispatch readback all).2 = all.2+one.2+two.2+8+choice.2 := by
  cases reached : all.1.1 with
  | none => simp only [streamResult,meteredSummaryChoice,reached,true_and]
  | some packet =>
    obtain ⟨entry,rest⟩ := packet
    simp only [streamResult,meteredSummaryChoice,reached,true_and]

private theorem meteredSummaryChoice_bound {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback : ℕ) (state : StackedSummary (Output n))
    (noSelectionFee : sampleSelectionFee state = 0) :
    let choice := meteredSummaryChoice setup extra dispatch readback (closeSummaries state).1.1
    choice.1.2 ≤ 20*(extra+1)^2+5 ∧ choice.2 ≤ (storedRoundFees (roundMeter state)).2+sampleSummaryWork state := by
  cases reached : state.1.1 with
  | none =>
    simp only [meteredSummaryChoice,closeSummaries,roundMeter,storedRoundFees,sampleSummaryWork,reached,Read.failure,
      Option.map_none,Option.bind_none,Option.getD_none,Nat.zero_le]
    exact ⟨trivial,trivial⟩
  | some packet =>
    obtain ⟨selected,rest⟩ := packet
    cases selected with
    | none =>
      simp only [meteredSummaryChoice,closeSummaries,roundMeter,storedRoundFees,sampleSummaryWork,reached,Read.failure,
        Option.map_none,Option.map_some,Option.bind_some,Option.getD_none,Nat.zero_le]
      exact ⟨trivial,trivial⟩
    | some summary =>
      have free : summary.minimum.1.charge = 0 := by
        simpa only [sampleSelectionFee,reached,Option.map_some,Option.bind_some,Option.getD_some] using noSelectionFee
      simp only [meteredSummaryChoice,closeSummaries,roundMeter,storedRoundFees,sampleSummaryWork,reached,
        Option.map_some,Option.bind_some,Option.getD_some,finishCalculated,free,Nat.zero_add,le_refl,true_and]
      omega

private theorem streamOrderedSummary_bound {n : ℕ} (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback cap paidCap : ℕ) (state : StackedSummary (Output n))
    (setupFee : setup.paid ≤ paidCap) (collectionFee : (roundMeter state).collected ≤ cap)
    (noSelectionFee : sampleSelectionFee state = 0) :
    let limit := paidCap+cap+(20*(extra+1)^2+5)
    let result := streamResult setup extra dispatch readback (closeSummaries state)
    result.1.2 ≤ limit ∧ result.2 ≤ storedRoundWork (roundMeter state)+sampleSummaryWork state+
      2*(BinaryRawRational.budget limit+4)+8 := by
  let limit := paidCap+cap+(20*(extra+1)^2+5)
  let closed := closeSummaries state
  let choice := meteredSummaryChoice setup extra dispatch readback closed.1.1
  obtain ⟨fee,work⟩ := meteredSummaryChoice_bound setup extra dispatch readback state noSelectionFee
  have amount : closed.1.2 ≤ cap := by
    simp only [closed,closeSummaries]
    simpa only [roundMeter] using collectionFee
  have capFit : setup.paid+closed.1.2+choice.1.2 ≤ limit := Nat.add_le_add (Nat.add_le_add setupFee amount) fee
  let one := BinaryNaturalOperations.add closed.1.2 choice.1.2
  let two := BinaryNaturalOperations.add setup.paid one.1
  obtain ⟨value,addition⟩ := finalSampleAdditions_bound setup.paid closed.1.2 choice.1.2 limit capFit
  obtain ⟨resultFee,resultWork⟩ := streamResult_counters setup extra dispatch readback closed
  change (streamResult setup extra dispatch readback closed).1.2 ≤ limit ∧
    (streamResult setup extra dispatch readback closed).2 ≤
      storedRoundWork (roundMeter state)+sampleSummaryWork state+2*(BinaryRawRational.budget limit+4)+8
  rw [resultFee,resultWork]
  refine ⟨value,?_⟩
  change one.2+two.2 ≤ _ at addition
  change choice.2 ≤ _ at work
  change closed.2+one.2+two.2+8+choice.2 ≤ _
  have initialWork : closed.2 = (roundMeter state).measured := by simp only [closed,closeSummaries,roundMeter]
  rw [initialWork]
  unfold storedRoundWork
  omega

private def sampleFeeBudget {R : Type*} [Semiring R] (samples cap : R) : R :=
  cap+5+samples*(cap+4)

private def sampleClosureBudget {R : Type*} [Semiring R] (samples cap preparation : R) : R :=
  preparation+sampleFeeBudget samples cap+(20*samples^2+5)

private def rawOrderedSampleWork {R : Type*} [Semiring R] (n width samples cap preparation : R) : R :=
  sampleSeedWork cap+samples*sampleRoundAllowance cap (sampleFeeBudget samples cap)+
    samples*sampleComparisonBudget n width+2*(BinaryRawRational.budget (sampleClosureBudget samples cap preparation)+4)+8

private theorem orderedSampleReference_paid {n width cap preparation : ℕ}
    (D : BinaryFractionalGuesses.Input n) (setup : BinaryAmplificationPreparation.Prepared n)
    (extra dispatch readback : ℕ) (reference : Bits → Read ((Output n×ℕ)×Bits)×ℕ) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (setupFee : setup.paid ≤ preparation)
    (fees : ∀ bits, (reference bits).1.2 ≤ cap ∧ PaidVertexSampling.planSelectionFee (reference bits) ≤ cap ∧
      (reference bits).2 ≤ cap) :
    let pending := descendSamples reference (extra+1) tape []
    let step := fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)
    let state := (pending.2.map sampleWord).foldl step pending.1
    let result := streamResult setup extra dispatch readback (closeSummaries state)
    result.1.2 ≤ sampleClosureBudget (extra+1) cap preparation ∧
      result.2 ≤ rawOrderedSampleWork n width (extra+1) cap preparation := by
  let pending := descendSamples reference (extra+1) tape []
  let frames := pending.2.map sampleWord
  let step := fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)
  let state := frames.foldl step pending.1
  let samples := extra+1
  let limit := sampleFeeBudget samples cap
  obtain ⟨⟨suffix,shape⟩,collected,measured,fitted⟩ :=
    descendSampleFee_bounds reference fees samples tape [] (by simp)
  change pending.1.1.1 = suffix.map (fun tail => (none,tail)) at shape
  change pending.1.1.2 ≤ cap+5 at collected
  change pending.1.2 ≤ sampleSeedWork cap at measured
  have count : frames.length ≤ samples := by
    simpa only [frames,pending,List.length_map,List.length_nil,Nat.zero_add] using
      descend_sample_count reference samples tape ([] : List (PendingSample (Output n)))
  have numeric (frame : AddressedSampleFrameCodec.Frame n) (seen : frame ∈ frames) :
      PendingFeesFit cap (wordSample frame) := by
    obtain ⟨saved,inside,rfl⟩ := List.mem_map.mp seen
    rw [wordSample_sampleWord]
    exact fitted saved inside
  have room : cap+5+frames.length*(cap+4) ≤ limit :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (cap+4) count) _
  have chosen : (storedRoundFees (roundMeter pending.1)).1 ≤ cap+5 := by
    cases suffix <;>
      simp only [roundMeter,storedRoundFees,shape,Option.map_none,Option.map_some,Option.bind_none,
        Option.bind_some,Option.getD_none,Nat.zero_le]
  have charged : storedRoundWork (roundMeter pending.1) ≤ sampleSeedWork cap := by
    cases suffix <;>
      simpa only [storedRoundWork,roundMeter,storedRoundFees,shape,Option.map_none,Option.map_some,
        Option.bind_none,Option.bind_some,Option.getD_none,Nat.add_zero] using measured
  have seedFits : SamplePricesFit (n*(width+1)+1) (viewStackedPrice pending.1) := by
    intro value rest seen
    cases suffix <;>
      simp only [viewStackedPrice,shape,Option.map_none,Option.map_some,Option.some.injEq,Prod.mk.injEq,
        reduceCtorEq,false_and] at seen
  have seedSelection : sampleSelectionFee pending.1 = 0 := by
    cases suffix <;> simp only [sampleSelectionFee,shape,Option.map_none,Option.map_some,Option.bind_none,
      Option.bind_some,Option.getD_none]
  have seedPrice : sampleSummaryWork pending.1 = 0 := by
    cases suffix <;> simp only [sampleSummaryWork,shape,Option.map_none,Option.map_some,Option.bind_none,
      Option.bind_some,Option.getD_none]
  obtain ⟨feesBound,_,roundWork⟩ := orderedFoldRoundMeter_fits D.costs width frames pending.1 numeric
    collected chosen room
  have collection : (roundMeter state).collected ≤ limit := feesBound.trans room
  have aggregateWork : storedRoundWork (roundMeter state) ≤
      sampleSeedWork cap+samples*sampleRoundAllowance cap limit :=
    roundWork.trans (Nat.add_le_add charged (Nat.mul_le_mul_right _ count))
  have allPrices := orderedFoldWork_le D.costs positive fields frames pending.1 seedFits
  have priceWork : sampleSummaryWork state ≤ samples*sampleComparisonBudget n width := by
    rw [seedPrice,Nat.zero_add] at allPrices
    exact allPrices.trans (Nat.mul_le_mul_right _ count)
  have noFee : sampleSelectionFee state = 0 := orderedFold_fee D.costs width frames pending.1 seedSelection
  obtain ⟨maximum,closing⟩ := streamOrderedSummary_bound setup extra dispatch readback limit preparation state
    setupFee collection noFee
  refine ⟨maximum,?_⟩
  change (streamResult setup extra dispatch readback (closeSummaries state)).2 ≤
    rawOrderedSampleWork n width samples cap preparation
  unfold rawOrderedSampleWork
  change _ ≤ sampleSeedWork cap+samples*sampleRoundAllowance cap limit+
    samples*sampleComparisonBudget n width+2*(BinaryRawRational.budget (sampleClosureBudget samples cap preparation)+4)+8
  exact closing.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add aggregateWork priceWork) _) _)

/-- Bound the recorded outer work after the row and sample comparisons use
framed machines. Both use the accepted source price widths and the
earlier addressed run's bound on its numerical phase charges. -/
def machineCoverRowsAndComparisonsBudget {R : Type*} [Semiring R] (n width rows samples earlier : R) : R :=
  let cap := coverRowFieldsBudget n width rows earlier
  sampleClosureBudget samples cap earlier+rawOrderedSampleWork n width samples cap earlier+
    streamedSampleRestorationBudget n rows samples cap

open Polynomial in
theorem machineCoverRowsAndComparisonsBudget_eval (n width rows samples earlier : Polynomial ℕ) (x : ℕ) :
    (machineCoverRowsAndComparisonsBudget n width rows samples earlier).eval x =
      machineCoverRowsAndComparisonsBudget (n.eval x) (width.eval x) (rows.eval x) (samples.eval x) (earlier.eval x) := by
  simp only [machineCoverRowsAndComparisonsBudget,coverRowFieldsBudget,
    PaidVertexSampling.machineRowPlanBudget_eval,sampleClosureBudget,rawOrderedSampleWork,
    streamedSampleRestorationBudget_eval,sampleRoundAllowance,sampleSeedWork,sampleFeeBudget,sampleComparisonBudget,
    AddressedMachineCutPrices.budget_eval,InputRationalComparisonOutput.budget_eval,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

attribute [local gcongr] PaidVertexSampling.machineRowPlanBudget_mono streamedSampleRestorationBudget_mono
  sampleComparisonBudget_mono in
theorem machineCoverRowsAndComparisonsBudget_mono {n N width W rows R samples S earlier E : ℕ}
    (dimension : n ≤ N) (fields : width ≤ W) (rowCount : rows ≤ R) (sampleCount : samples ≤ S)
    (prior : earlier ≤ E) :
    machineCoverRowsAndComparisonsBudget n width rows samples earlier ≤
      machineCoverRowsAndComparisonsBudget N W R S E := by
  simp only [machineCoverRowsAndComparisonsBudget,coverRowFieldsBudget,rawOrderedSampleWork,sampleClosureBudget,
    sampleFeeBudget,sampleSeedWork,sampleRoundAllowance,BinaryRawRational.budget]
  gcongr

theorem runWithMachineCoverRowsAndComparisons_paid {n width B : ℕ}
    (D : BinaryFractionalGuesses.Input n) (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ)
    (plan : PhysicalCoverReader.Plan n) (dispatch readback : ℕ) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (accounted : ∀ T input bits out, (round T input bits).1 = some out → out.paid ≤ (round T input bits).2)
    (paid : ∀ bits, let run := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback bits
      run.1.2+run.2 ≤ B) :
    let result := runWithMachineCoverRowsAndComparisons D round draw extra confidence plan dispatch readback tape positive fields
    result.1.2+result.2 ≤ machineCoverRowsAndComparisonsBudget n width (ChargedPhysicalVertexSolver.rowsCount plan) (extra+1) B := by
  let setup := BinaryAmplificationPreparation.prepare D.costs draw extra confidence
  let prepared := prepareSharedStorage plan extra
  let rows := ChargedPhysicalVertexSolver.rowsCount plan
  let cap := coverRowFieldsBudget n width rows B
  let old := PaidVertexSampling.fromPlanWithFrameStack D setup.costs round setup.trials plan
  let reference bits := PaidVertexSampling.fromPlanWithMachineRows D setup.costs round setup.trials plan bits positive fields
  let one : ℕ → ArenaSample n := fun index arena bits =>
    PaidVertexSampling.fromPlanWithMachineRowsInArena D setup.costs round setup.trials plan index arena bits positive fields
  have larger : B ≤ cap := Nat.le_add_right _ _
  have oldFees := firstPlanFees_of_addressed_paid D round draw extra confidence plan dispatch readback accounted paid
  have newFees := machineRowSampleFees_of_paid D round draw extra confidence plan dispatch readback positive fields accounted paid
  have frameWidth (bits : Bits) : (old bits).1.2.size ≤ cap :=
    (BinaryNaturalOperations.size_le_self _).trans ((oldFees bits).1.trans larger)
  have fits (bits : Bits) : (reference bits).1.2 ≤ cap ∧
      PaidVertexSampling.planSelectionFee (reference bits) ≤ cap ∧ (reference bits).2 ≤ cap := by
    obtain ⟨first,selected,work⟩ := newFees bits
    exact ⟨first.trans larger,selected.trans larger,work⟩
  have ready : RowsInArena rows cap one reference := by
    intro A H W index arena logical bits represented extent range indices heap words
    exact PaidVertexSampling.fromPlanWithMachineRowsInArena_spec D setup.costs round setup.trials plan index arena logical bits
      positive fields (fun _ _ _ _ _ _ reached => accounted _ _ _ _ reached) (frameWidth bits)
      represented extent range indices heap words
  have setupCost : setup.paid ≤ B := by
    let prior := runWithPlanAddressedStackWork D round draw extra confidence plan dispatch readback []
    have base : setup.paid ≤ prior.1.2 := by
      simp only [prior,runWithPlanAddressedStackWork,streamResult,BinaryNaturalOperations.add_value,setup]
      exact Nat.le_add_right _ _
    exact base.trans ((Nat.le_add_right _ _).trans (paid []))
  let step := fun summary frame => resumeOrderedSample D.costs width summary (wordSample frame)
  let growth := fun slots : ℕ => 5*slots+5
  have valid : ∀ A H W F, SampleRestoreContract (n:=n) restoreStreamedSampleFrames A H W F
      (growth A) (streamedSampleReadBudget n A H W F) := fun _ _ _ _ => restoreStreamedSampleFrames_spec
  obtain ⟨saved,found,summary,savedWork⟩ := preparedSharedSamples_spec restoreStreamedSampleFrames growth
    (streamedSampleReadBudget n) valid plan extra one reference ready (fun bits => widthFromPlanFees (fits bits)) step tape
  let matchWork := streamResult setup extra dispatch readback (closeSummaries saved.summary)
  have final : matchWork.1.2 ≤ sampleClosureBudget (extra+1) cap B ∧
      matchWork.2 ≤ rawOrderedSampleWork n width (extra+1) cap B := by
    dsimp only [matchWork]
    rw [summary]
    exact orderedSampleReference_paid D setup extra dispatch readback reference tape positive fields setupCost fits
  change (finishSharedStorage setup extra dispatch readback prepared.work
      (storeSharedSamplesUsing restoreStreamedSampleFrames (one prepared.samples) step prepared.samples prepared.arena tape)).1.2+
    (finishSharedStorage setup extra dispatch readback prepared.work
      (storeSharedSamplesUsing restoreStreamedSampleFrames (one prepared.samples) step prepared.samples prepared.arena tape)).2 ≤ _
  rw [found]
  change matchWork.1.2+(matchWork.2+saved.work+prepared.work) ≤ _
  change saved.work+prepared.work ≤ streamedSampleRestorationBudget n rows (extra+1) cap at savedWork
  change _ ≤ sampleClosureBudget (extra+1) cap B+rawOrderedSampleWork n width (extra+1) cap B+
    streamedSampleRestorationBudget n rows (extra+1) cap
  simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add final.1 final.2) savedWork

end DirectedFlowCutGap.PaidVertexAmplification
