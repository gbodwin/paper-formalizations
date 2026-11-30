import DirectedFlowCutGap.PairedCutSearch
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Sequential paired selection retains the work already spent if either
mode rejects its literal tape. The successful result uses the second suffix. -/
namespace DirectedFlowCutGap.MeasuredPairedCutSearch

open BinaryArithmetic BinaryRational
open PhysicalCoverAccess (Read)
open PairedCutSearch (Result)

abbrev Solver (A : Type) := Bits → Read (A × Bits)

private def result {A : Type} (out : Read (A × Bits)) : Option (Result A) :=
  out.1.map fun (value,suffix) => ⟨value,suffix,out.2⟩

def run {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A) (tape : Bits) : Read (A × Bits) :=
  let first := mass tape
  match first.1 with
  | none => (none,first.2+4)
  | some (a,rest) =>
    let second := size rest
    match second.1 with
    | none => (none,first.2+second.2+8)
    | some (b,suffix) =>
      let chosen := PairedCutSearch.select score a b
      (some (chosen.1,suffix),first.2+second.2+chosen.2+8)

theorem run_value {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A) (tape : Bits) :
    (run score mass size tape).1=
      (PairedCutSearch.run score (fun t => result (mass t)) (fun t => result (size t)) tape).map Result.observe := by
  cases first : (mass tape).1 with
  | none => simp [run,result,PairedCutSearch.run,first]
  | some a =>
    obtain ⟨value,suffix⟩ := a
    cases second : (size suffix).1 with
    | none => simp [run,result,PairedCutSearch.run,first,second]
    | some b =>
      obtain ⟨other,tail⟩ := b
      simp [run,result,PairedCutSearch.run,Result.observe,first,second]

private theorem result_observe {A : Type} (out : Read (A × Bits)) : (result out).map Result.observe=out.1 := by
  unfold result
  cases out.1 with
  | none => rfl
  | some pair => cases pair; rfl

private theorem result_output {A : Type} (out : Read (A × Bits)) : (result out).map Result.output=out.1.map Prod.fst := by
  have same := congrArg (Option.map Prod.fst) (result_observe out)
  simpa only [Option.map_map,Result.observe,Function.comp_def] using same

theorem run_observe {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A)
    (first second : FiniteDrawTrees.Tree A)
    (hM : ∀ bits, (mass bits).1=PairedCutSearch.observeTape first bits)
    (hS : ∀ bits, (size bits).1=PairedCutSearch.observeTape second bits) (tape : Bits) :
    (run score mass size tape).1=PairedCutSearch.observeTape (PairedCutSearch.tree score first second) tape := by
  rw [run_value]
  exact PairedCutSearch.run_observe _ _ _ _ _
    (fun bits => (result_observe (mass bits)).trans (hM bits)) (fun bits => (result_observe (size bits)).trans (hS bits)) tape

theorem run_paid {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A) {P Q S : ℕ}
    (first : ∀ tape, (mass tape).2≤P) (second : ∀ tape, (size tape).2≤Q)
    (select : ∀ a b, (PairedCutSearch.select score a b).2≤S) (tape : Bits) :
    (run score mass size tape).2≤P+Q+S+8 := by
  have front := first tape
  cases first : (mass tape).1 with
  | none => simp only [run,first]; omega
  | some a =>
    obtain ⟨value,suffix⟩ := a
    have tail := second suffix
    cases second : (size suffix).1 with
    | none => simp only [run,first,second]; omega
    | some b =>
      obtain ⟨other,rest⟩ := b
      have chosen := select value other
      simp only [run,first,second]
      omega

theorem run_refines {A : Type} (score : A → Fraction × ℕ) (mass size oldMass oldSize : Solver A)
    (first : ∀ tape, (mass tape).1=(oldMass tape).1 ∧ (mass tape).2 ≤ (oldMass tape).2)
    (second : ∀ tape, (size tape).1=(oldSize tape).1 ∧ (size tape).2 ≤ (oldSize tape).2)
    (tape : Bits) : (run score mass size tape).1=(run score oldMass oldSize tape).1 ∧
      (run score mass size tape).2 ≤ (run score oldMass oldSize tape).2 := by
  have known := first tape
  cases massResult : (mass tape).1 with
  | none =>
    have absent : (oldMass tape).1=none := known.1.symm.trans massResult
    simp only [run,massResult,absent,true_and]
    omega
  | some result =>
    obtain ⟨a,rest⟩ := result
    have present : (oldMass tape).1=some (a,rest) := known.1.symm.trans massResult
    have reached := second rest
    cases sizeResult : (size rest).1 with
    | none =>
      have absent : (oldSize rest).1=none := reached.1.symm.trans sizeResult
      simp only [run,massResult,present,sizeResult,absent,true_and]
      omega
    | some result =>
      obtain ⟨b,suffix⟩ := result
      have selected : (oldSize rest).1=some (b,suffix) := reached.1.symm.trans sizeResult
      simp only [run,massResult,present,sizeResult,selected,true_and]
      omega

def addWork {A : Type} (work : ℕ) (mass : Solver A) : Solver A := fun tape =>
  let r := mass tape
  (r.1,work+r.2)

theorem run_addWork {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A)
    (work : ℕ) (tape : Bits) :
    run score (addWork work mass) size tape = addWork work (run score mass size) tape := by
  cases first : (mass tape).1 with
  | none => simp [run,addWork,first,Nat.add_assoc]
  | some a =>
    obtain ⟨out,suffix⟩ := a
    cases second : (size suffix).1 with
    | none => simp [run,addWork,first,second,Nat.add_assoc]
    | some b => cases b; simp [run,addWork,first,second,Nat.add_assoc]

private theorem run_addWork_size {A : Type} (score : A → Fraction × ℕ) (mass size : Solver A)
    (fee : ℕ) (tape : Bits) :
    (run score mass (addWork fee size) tape).1=(run score mass size tape).1 ∧
      (run score mass (addWork fee size) tape).2 ≤ (run score mass size tape).2+fee := by
  cases first : (mass tape).1 with
  | none =>
    simp only [run,first,true_and]
    exact Nat.le_add_right _ _
  | some a =>
    obtain ⟨value,suffix⟩ := a
    cases second : (size suffix).1 with
    | none =>
      simp only [run,first,addWork,second,true_and]
      omega
    | some b =>
      obtain ⟨other,rest⟩ := b
      simp only [run,first,addWork,second,true_and]
      omega

theorem run_refines_with_work {A : Type} (score : A → Fraction × ℕ) (mass size oldMass oldSize : Solver A)
    {P Q : ℕ} (first : ∀ tape, (mass tape).1=(oldMass tape).1 ∧ (mass tape).2≤(oldMass tape).2+P)
    (second : ∀ tape, (size tape).1=(oldSize tape).1 ∧ (size tape).2≤(oldSize tape).2+Q) (tape : Bits) :
    (run score mass size tape).1=(run score oldMass oldSize tape).1 ∧
      (run score mass size tape).2≤(run score oldMass oldSize tape).2+P+Q := by
  have compared := run_refines score mass size (addWork P oldMass) (addWork Q oldSize)
    (fun bits => by simpa only [addWork,Nat.add_comm] using first bits)
    (fun bits => by simpa only [addWork,Nat.add_comm] using second bits) tape
  rw [run_addWork] at compared
  simp only [addWork] at compared
  have tail := run_addWork_size score oldMass oldSize Q tape
  exact ⟨compared.1.trans tail.1,by omega⟩

open FiniteDrawTrees in
theorem complete {A : Type} (solver : Solver A) (tree : FiniteDrawTrees.Tree A)
    (observed : ∀ bits, (solver bits).1=PairedCutSearch.observeTape tree bits)
    {k : ℕ} (within : Within k tree) (binary : LazyFairBitTrees.Binary tree)
    {valid : A → Prop} (legal : ∀ a ∈ (ideal tree).support, valid a)
    (tape : Bits) (enough : k≤tape.length) :
    ∃ a used, (solver tape).1=some (a,tape.drop used) ∧ used≤k ∧ valid a := by
  obtain ⟨answer,used,found,tail,charge,good⟩ := PairedCutSearch.complete (fun bits => result (solver bits)) tree
    (fun bits => (result_observe (solver bits)).trans (observed bits)) within binary legal tape enough
  refine ⟨answer.output,used,?_,charge,good⟩
  rw [← result_observe (solver tape),found]
  simp only [Option.map_some,Result.observe,tail]

open FiniteDrawTrees in
theorem fairTape {A : Type} (solver : Solver A) (tree : FiniteDrawTrees.Tree A)
    (observed : ∀ bits, (solver bits).1=PairedCutSearch.observeTape tree bits)
    {k : ℕ} (within : Within k tree) (binary : LazyFairBitTrees.Binary tree) :
    (EncodedSolverBits.fairTape k).map (fun bits => (solver bits).1.map Prod.fst)=(ideal tree).map some := by
  have exactLaw := PairedCutSearch.fairTape (fun bits => result (solver bits)) tree
    (fun bits => (result_observe (solver bits)).trans (observed bits)) within binary
  simpa only [result_output] using exactLaw

open FiniteAmplification in
theorem optional_probability {A : Type} (law : PMF A) (P : A → Prop) :
    probability (law.map some) (fun out => out.elim False P)=probability law P := by
  unfold probability
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Safely recover the typed output of one original wire. The checked tag
precedes dependent elimination, and the tape suffix is returned verbatim. -/
def unpack {A : ℕ → Type} (n : ℕ) (out : Σ m, A m × Bits) : Option (A n × Bits) :=
  if same : out.1=n then some ((same ▸ out.2.1),out.2.2) else none

@[simp] theorem unpack_tag {A : ℕ → Type} {n : ℕ} (out : A n × Bits) :
    unpack n (⟨n,out⟩ : Σ m, A m × Bits)=some out := by cases out; simp [unpack]

theorem unpack_map {A : ℕ → Type} {n : ℕ} (out : Option (A n × Bits)) :
    (out.map (fun x => (⟨n,x⟩ : Σ m, A m × Bits))).bind (unpack n)=out := by
  cases out with
  | none => rfl
  | some set => exact unpack_tag set

end DirectedFlowCutGap.MeasuredPairedCutSearch
