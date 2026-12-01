import DirectedFlowCutGap.InputRationalRowComparison
import DirectedFlowCutGap.MeasuredPairedCutSearch

/-! Compare the two cut-price rows with a single source-driven machine.
The machine compares the exact two sums and selects the first on a tie. -/
namespace DirectedFlowCutGap.MachinePairedRowSearch

open BinaryArithmetic BinaryRational Polynomial
open PhysicalCoverAccess (Read)
open MeasuredPairedCutSearch (Solver)
open InputRationalRowComparison (prepareInputs prepareInputs_spec preparationBudget
  observe observe_spec observationBudget observationBudget_eval fuelBudget)

def budget {R : Type*} [Semiring R] (count width : R) : R :=
  preparationBudget count width+observationBudget count width

theorem budget_eval (count width : Polynomial ℕ) (size : ℕ) :
    (budget count width).eval size = budget (count.eval size) (width.eval size) := by
  simp only [budget,preparationBudget,observationBudget_eval,eval_add,eval_mul,eval_ofNat]

def Reader (A : Type) := A → Read (List Fraction)

def Fits {A : Type} (read : Reader A) (score : A → Fraction × ℕ) (count width fee : ℕ) : Prop :=
  ∀ output, ∃ row, (read output).1 = some row ∧
    (score output).1 = (BinaryFractionalRows.sum row).1 ∧
    (read output).2 ≤ (score output).2+fee ∧
    row.length ≤ count ∧ ∀ field ∈ row, StoredBounded field width

def select {A : Type} (read : Reader A) (count width : ℕ) (a b : A) : Read A :=
  let first := read a
  let second := read b
  match first.1, second.1 with
  | some left, some right =>
    let wire := prepareInputs left right
    let checked := observe wire.1 (fuelBudget count width)
    (checked.1.map fun (preferFirst,_) => if preferFirst then a else b,
      first.2+second.2+wire.2+checked.2+8)
  | _, _ => (none,first.2+second.2+8)

set_option maxRecDepth 2048 in
theorem select_refines {A : Type} (read : Reader A) (score : A → Fraction × ℕ)
    {count width fee : ℕ} (fits : Fits read score count width fee) (a b : A) :
    (select read count width a b).1 = some (PairedCutSearch.select score a b).1 ∧
      (select read count width a b).2 ≤
        (PairedCutSearch.select score a b).2+fee+fee+budget count width := by
  obtain ⟨left,leftRow,leftScore,leftPaid,leftSize,leftFits⟩ := fits a
  obtain ⟨right,rightRow,rightScore,rightPaid,rightSize,rightFits⟩ := fits b
  obtain ⟨wire,sourcePaid⟩ := prepareInputs_spec left right leftSize rightSize leftFits rightFits
  obtain ⟨winner,observedPaid⟩ := observe_spec left right [] leftSize rightSize leftFits rightFits
  simp only [List.append_nil] at winner observedPaid
  simp only [select,leftRow,rightRow,wire,winner,Option.map_some,PairedCutSearch.select,leftScore,rightScore,true_and]
  unfold budget
  omega

def run {A : Type} (read : Reader A) (count width : ℕ) (mass size : Solver A) (tape : Bits) : Read (A × Bits) :=
  let first := mass tape
  match first.1 with
  | none => (none,first.2+4)
  | some (a,tail) =>
    let second := size tail
    match second.1 with
    | none => (none,first.2+second.2+8)
    | some (b,suffix) =>
      let chosen := select read count width a b
      (chosen.1.map (·,suffix),first.2+second.2+chosen.2+8)

theorem run_refines {A : Type} (read : Reader A) (score : A → Fraction × ℕ)
    {count width fee : ℕ} (fits : Fits read score count width fee) (mass size : Solver A) (tape : Bits) :
    (run read count width mass size tape).1 = (MeasuredPairedCutSearch.run score mass size tape).1 ∧
      (run read count width mass size tape).2 ≤
        (MeasuredPairedCutSearch.run score mass size tape).2+fee+fee+budget count width := by
  cases first : (mass tape).1 with
  | none =>
    simp only [run,MeasuredPairedCutSearch.run,first,true_and]
    omega
  | some left =>
    obtain ⟨a,rest⟩ := left
    cases second : (size rest).1 with
    | none =>
      simp only [run,MeasuredPairedCutSearch.run,first,second,true_and]
      omega
    | some right =>
      obtain ⟨b,suffix⟩ := right
      obtain ⟨same,paid⟩ := select_refines read score fits a b
      simp only [run,MeasuredPairedCutSearch.run,first,second,same,Option.map_some,true_and]
      omega

theorem run_values {A : Type} (read : Reader A) (count width : ℕ)
    (first second priorFirst priorSecond : Solver A) (tape : Bits)
    (firstValue : ∀ bits, (first bits).1=(priorFirst bits).1)
    (secondValue : ∀ bits, (second bits).1=(priorSecond bits).1) :
    (run read count width first second tape).1 = (run read count width priorFirst priorSecond tape).1 := by
  simp only [run,firstValue]
  cases seen : (priorFirst tape).1 with
  | none => rfl
  | some step =>
    obtain ⟨cut,rest⟩ := step
    simp only [secondValue]
    cases (priorSecond rest).1 <;> rfl

/-- A reached mode may spend an allowance depending on its previous measured work.
The previous paired run dominates every mode that is actually reached. -/
theorem run_work_le_with_allowance {A : Type} (read : Reader A) (count width : ℕ)
    (first second priorFirst priorSecond : Solver A) (tape : Bits) {p q : ℕ → ℕ}
    (firstAllowance : Monotone p) (secondAllowance : Monotone q)
    (firstRefines : ∀ bits, (first bits).1 = (priorFirst bits).1 ∧
      (first bits).2 ≤ (priorFirst bits).2+p (priorFirst bits).2)
    (secondRefines : ∀ bits, (second bits).1 = (priorSecond bits).1 ∧
      (second bits).2 ≤ (priorSecond bits).2+q (priorSecond bits).2) :
    let prior := (run read count width priorFirst priorSecond tape).2
    (run read count width first second tape).2 ≤ prior+p prior+q prior := by
  obtain ⟨firstValue,firstWork⟩ := firstRefines tape
  cases seen : (priorFirst tape).1 with
  | none =>
    simp only [run,firstValue,seen]
    have firstFee := firstAllowance (Nat.le_add_right (priorFirst tape).2 4)
    omega
  | some step =>
    obtain ⟨cut,rest⟩ := step
    obtain ⟨secondValue,secondWork⟩ := secondRefines rest
    have both (closing : ℕ) :
        (first tape).2+(second rest).2+closing ≤
          ((priorFirst tape).2+(priorSecond rest).2+closing) +
            p ((priorFirst tape).2+(priorSecond rest).2+closing) +
            q ((priorFirst tape).2+(priorSecond rest).2+closing) := by
      have firstCap : (priorFirst tape).2 ≤ (priorFirst tape).2+(priorSecond rest).2+closing := by omega
      have secondCap : (priorSecond rest).2 ≤ (priorFirst tape).2+(priorSecond rest).2+closing := by omega
      have firstFee := firstAllowance firstCap
      have secondFee := secondAllowance secondCap
      omega
    cases compared : (priorSecond rest).1 with
    | none =>
      simp only [run,firstValue,seen,secondValue,compared]
      exact both 8
    | some step =>
      obtain ⟨cut',suffix⟩ := step
      simp only [run,firstValue,seen,secondValue,compared]
      simpa only [Nat.add_assoc] using both ((select read count width cut cut').2+8)

theorem run_work_le {A : Type} (read : Reader A) (count width : ℕ)
    (first second priorFirst priorSecond : Solver A) (tape : Bits) {p q : ℕ}
    (firstRefines : ∀ bits, (first bits).1 = (priorFirst bits).1 ∧ (first bits).2 ≤ (priorFirst bits).2+p)
    (secondRefines : ∀ bits, (second bits).1 = (priorSecond bits).1 ∧ (second bits).2 ≤ (priorSecond bits).2+q) :
    (run read count width first second tape).2 ≤ (run read count width priorFirst priorSecond tape).2+p+q :=
  run_work_le_with_allowance read count width first second priorFirst priorSecond tape
    (p:=fun _ => p) (q:=fun _ => q) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) firstRefines secondRefines

end DirectedFlowCutGap.MachinePairedRowSearch
