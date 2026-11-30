import DirectedFlowCutGap.AddressedHeapHeavyResidual
import DirectedFlowCutGap.AddressedRationalFields

/-! Read both rational fields of the heavy residual from physical words. The
caller-facing fee accounts for the original field widths. -/
namespace DirectedFlowCutGap.AddressedHeapRationalResidual

open EncodedUnitCostReplication (Input)
open EncodedHeavyVertexPreparation (Residual)
open RawNonnegativeRational (Code)
open VertexReductionWidths (InputFits)
open BinaryVertexReductionArithmetic (batch batch_value)
open MeasuredHeavyResidual (FieldBuilder)
open AddressedHeapHeavyResidual (matrixBudget)

def fields : FieldBuilder := fun {_ _} D doubled labels =>
  let lengths := AddressedRationalFields.readVector doubled labels
  let prices := AddressedRationalFields.readVector D.costs labels
  ((lengths.1,prices.1),lengths.2+prices.2+8)

theorem fields_value : FieldBuilder.Sound fields := by
  intro n k D doubled labels
  obtain ⟨_,lengths⟩ := AddressedRationalFields.exists_fits doubled
  obtain ⟨_,prices⟩ := AddressedRationalFields.exists_fits D.costs
  obtain ⟨_,_,actualLengths⟩ := AddressedRationalFields.readVector_spec doubled labels lengths
  obtain ⟨_,_,actualPrices⟩ := AddressedRationalFields.readVector_spec D.costs labels prices
  simp only [fields,actualLengths,actualPrices]

private def fieldsBudget {R : Type*} [Semiring R] (n b : R) : R :=
  (AddressedRationalFields.budget n n (b+1)+8*n+4)+(AddressedRationalFields.budget n n b+8*n+4)+8

private theorem fields_paid {n k b : ℕ} (D : Input n) (doubled : Vector Code n) (labels : Vector (Fin n) k)
    (fits : InputFits D b) (lengths : ∀ i : Fin n, doubled[i.val].Bounded (b+1)) (size : k ≤ n) :
    (fields D doubled labels).2 ≤ fieldsBudget n b := by
  obtain ⟨lengthFee,lengthWork,lengthData⟩ := AddressedRationalFields.readVector_spec doubled labels lengths
  obtain ⟨priceFee,priceWork,priceData⟩ := AddressedRationalFields.readVector_spec D.costs labels fits.costs
  have grow (b : ℕ) : AddressedRationalFields.budget n k b+8*k+4 ≤ AddressedRationalFields.budget n n b+8*n+4 :=
    Nat.add_le_add_right (Nat.add_le_add (AddressedRationalFields.budget_mono le_rfl size le_rfl)
      (Nat.mul_le_mul_left 8 size)) 4
  simp only [fields,lengthData,priceData]
  exact Nat.add_le_add_right (Nat.add_le_add (lengthWork.trans (grow (b+1))) (priceWork.trans (grow b))) 8

def budget {R : Type*} [Semiring R] (n b : R) : R :=
  MeasuredHeavyResidual.budgetWithLayout n (matrixBudget n) (fieldsBudget n b)

def prepare {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  MeasuredHeavyResidual.prepareWithLayout AddressedHeapHeavyResidual.matrix fields D

theorem prepare_charge {n b : ℕ} (D : Input n) (fits : InputFits D b) :
    ∃ fee ≤ budget n b, prepare D=(BinaryHeavyPreparation.prepare D,fee) := by
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  have lengths (i : Fin n) : double.1[i.val].Bounded (b+1) := by
    simp only [double,batch_value,Vector.getElem_ofFn,BinaryRawRational.mul_value]
    have two : (Code.ofNat 2).Bounded 1 := ⟨by decide,by decide⟩
    simpa only [Nat.add_comm] using Code.bounded_mul two (fits.weights i)
  exact MeasuredHeavyResidual.prepareWithLayout_charge AddressedHeapHeavyResidual.matrix
    AddressedHeapHeavyResidual.matrix_value fields fields_value D
    (fun labels size => AddressedHeapHeavyResidual.matrix_paid D.adjacency labels size)
    (fun labels size => fields_paid D double.1 labels fits lengths size)

theorem budget_mono {n N b B : ℕ} (size : n ≤ N) (width : b ≤ B) : budget n b ≤ budget N B := by
  apply MeasuredHeavyResidual.budgetWithLayout_mono size
  · have matrix := AddressedSurvivorMatrix.budget_mono size size
    unfold matrixBudget
    gcongr
  · have lengths := AddressedRationalFields.budget_mono size size (Nat.add_le_add_right width 1)
    have prices := AddressedRationalFields.budget_mono size size width
    unfold fieldsBudget
    gcongr

theorem budget_eval (n b : Polynomial ℕ) (x : ℕ) :
    (budget n b).eval x=budget (n.eval x) (b.eval x) := by
  simp [budget,MeasuredHeavyResidual.budgetWithLayout_eval,matrixBudget,fieldsBudget,
    AddressedSurvivorMatrix.budget_eval,AddressedRationalFields.budget_eval]

end DirectedFlowCutGap.AddressedHeapRationalResidual
