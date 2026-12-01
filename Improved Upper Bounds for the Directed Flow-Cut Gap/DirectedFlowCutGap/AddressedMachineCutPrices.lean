import DirectedFlowCutGap.InputRationalRowComparison
import DirectedFlowCutGap.InputRationalRowSum
import DirectedFlowCutGap.AddressedCutPrices

/-! Read the selected flags and price fields from addressed storage, and
compute one exact cut price on the framed rational sum interpreter. -/
namespace DirectedFlowCutGap.AddressedMachineCutPrices

open BinaryArithmetic BinaryRational Polynomial
open BinaryFractionalRows (Row get)
open PhysicalCoverAccess (Read)
open InputRationalRowComparison (prepareInputs prepareInputs_spec preparationBudget)

def read {n : ℕ} (costs : Row n) (width : ℕ) : EncodedVertexSolver.Output n → Read Fraction
  | .cut mask =>
    match AddressedCutPrices.maskFields costs mask with
    | none => (none,4)
    | some (fields,work) =>
      let ready := prepareInputs fields []
      let answer := InputRationalRowSum.observe ready.1 (InputRationalRowSum.fuelBudget n width)
      (answer.1.map Prod.fst,work+ready.2+answer.2+8)
  | .invalid | .infeasible _ => (some zero,0)

def budget {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedCutPrices.budget n width+preparationBudget n width+InputRationalRowSum.observationBudget n width+8

theorem budget_eval (n width : Polynomial ℕ) (size : ℕ) :
    (budget n width).eval size = budget (n.eval size) (width.eval size) := by
  simp only [budget,preparationBudget,AddressedCutPrices.budget_eval,InputRationalRowSum.observationBudget_eval,
    eval_add,eval_mul,eval_ofNat]

theorem budget_mono {n N width W : ℕ} (rows : n≤N) (fields : width≤W) :
    budget n width≤budget N W := by
  have prepare : preparationBudget n width≤preparationBudget N W := by
    unfold preparationBudget
    gcongr
  unfold budget
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (AddressedCutPrices.budget_mono rows fields) prepare)
      (InputRationalRowSum.observationBudget_mono rows fields)) 8

theorem read_spec {n width : ℕ} (costs : Row n) (out : EncodedVertexSolver.Output n)
    (positive : 1≤width) (stored : ∀ i, StoredBounded (get costs i) width) :
    (read costs width out).1 = some (BinaryCutPriceSelection.cutScore costs out).1 ∧
      (read costs width out).2 ≤ budget n width := by
  cases out with
  | invalid | infeasible _ => exact ⟨rfl,Nat.zero_le _⟩
  | cut mask =>
    obtain ⟨work,workPaid,arrived⟩ := AddressedCutPrices.maskFields_spec costs mask stored
    let row := BinaryCutPriceSelection.fields costs mask
    have length : row.length=n := by simp [row,BinaryCutPriceSelection.fields]
    have fieldsFit : ∀ price ∈ row, StoredBounded price width := by
      intro price present
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
      split
      · exact stored i
      · exact ⟨by simp [zero],by simpa [zero] using positive⟩
    have emptyFit : ∀ price ∈ ([] : List Fraction), StoredBounded price width := by simp
    obtain ⟨wire,prepPaid⟩ := prepareInputs_spec row [] length.le (Nat.zero_le n) fieldsFit emptyFit
    have literal : (prepareInputs row []).1=InputRationalRowSum.encode row++[false] := wire
    obtain ⟨answer,outPaid⟩ := InputRationalRowSum.observe_spec row [false] length.le fieldsFit
    have paid : (InputRationalRowSum.observe (InputRationalRowSum.encode row++[false])
        (InputRationalRowSum.fuelBudget n width)).2 ≤ InputRationalRowSum.observationBudget n width := outPaid
    simp only [read,arrived,← show row=BinaryCutPriceSelection.fields costs mask from rfl, literal,
      answer,Option.map_some,BinaryCutPriceSelection.cutScore,BinaryCutPriceSelection.maskScore]
    refine ⟨trivial,?_⟩
    unfold budget
    omega

/-- Keep the proved exact price and account for the executed score in the
work component used by the amplifier's price fold. -/
def scoreWithWork {n : ℕ} (costs : Row n) (width : ℕ) (out : EncodedVertexSolver.Output n) :
    (Fraction × ℕ) × ℕ :=
  let answer := read costs width out
  ((answer.1.getD zero,0),answer.2)

theorem scoreWithWork_spec {n width : ℕ} (costs : Row n) (out : EncodedVertexSolver.Output n)
    (positive : 1≤width) (stored : ∀ i, StoredBounded (get costs i) width) :
    (scoreWithWork costs width out).1.1 = (BinaryCutPriceSelection.cutScoreWithControl costs out).1.1 ∧
      (scoreWithWork costs width out).1.2 = 0 ∧ (scoreWithWork costs width out).2 ≤ budget n width := by
  obtain ⟨exactPrice,paid⟩ := read_spec costs out positive stored
  simp only [scoreWithWork,exactPrice,Option.getD_some,BinaryCutPriceSelection.cutScore_control_value,true_and]
  exact paid

end DirectedFlowCutGap.AddressedMachineCutPrices
