import DirectedFlowCutGap.AddressedMachineCutPrices

/-! Keep the existing sample order and price comparison while computing
each reached rational price on the addressed row-sum interpreter. -/
namespace DirectedFlowCutGap.MachineSamplePriceFold

open BinaryRational
open BinaryFractionalRows (Row get)
open BinaryCutPriceSelection (Choice minimumWithControl minimumWithControl_value
  minimumWithControl_paid minimumControlBudget cutScore cutScore_charge cutScoreWithControl cutScore_control_value)
open EncodedVertexSolver (Output)

def minimum {n : ℕ} (costs : Row n) (width extra : ℕ) (samples : Fin (extra+1) → Output n) :
    Choice (Output n) × ℕ :=
  minimumWithControl (AddressedMachineCutPrices.scoreWithWork costs width) extra samples

private theorem minimum_agrees {A : Type} (next old : A → Fraction × ℕ) (same : ∀ a, (next a).1=(old a).1)
    (extra : ℕ) (samples : Fin (extra+1) → A) :
    (BinaryCutPriceSelection.minimum next extra samples).value =
      (BinaryCutPriceSelection.minimum old extra samples).value ∧
    (BinaryCutPriceSelection.minimum next extra samples).price =
      (BinaryCutPriceSelection.minimum old extra samples).price := by
  induction extra with
  | zero => exact ⟨rfl,same (samples 0)⟩
  | succ extra ih =>
    obtain ⟨winner,price⟩ := ih (Fin.tail samples)
    simp only [BinaryCutPriceSelection.minimum,same,price]
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨winner,rfl⟩

theorem minimum_refines {n width : ℕ} (costs : Row n) (extra : ℕ)
    (samples : Fin (extra+1) → Output n) (positive : 1≤width)
    (fields : ∀ i, StoredBounded (get costs i) width) :
    (minimum costs width extra samples).1.value = (minimumWithControl (cutScoreWithControl costs) extra samples).1.value ∧
      (minimum costs width extra samples).1.price = (minimumWithControl (cutScoreWithControl costs) extra samples).1.price := by
  unfold minimum
  simp only [minimumWithControl_value]
  exact minimum_agrees _ _ (fun out => (AddressedMachineCutPrices.scoreWithWork_spec costs out positive fields).1) extra samples

def selectionFee {R : Type*} [Semiring R] (n width extra : R) : R :=
  extra*(2048*(n*(width+1)+2)^2)

def budget {R : Type*} [Semiring R] (n width extra : R) : R :=
  minimumControlBudget extra (AddressedMachineCutPrices.budget n width) (selectionFee n width extra)

theorem selectionFee_mono {n N width W extra E : ℕ} (rows : n ≤ N) (fields : width ≤ W) (samples : extra ≤ E) :
    selectionFee n width extra ≤ selectionFee N W E := by
  unfold selectionFee
  gcongr

open Polynomial in
theorem selectionFee_eval (n width extra : Polynomial ℕ) (x : ℕ) :
    (selectionFee n width extra).eval x = selectionFee (n.eval x) (width.eval x) (extra.eval x) := by
  simp only [selectionFee,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem budget_mono {n N width W extra E : ℕ} (rows : n ≤ N) (fields : width ≤ W) (samples : extra ≤ E) :
    budget n width extra ≤ budget N W E :=
  BinaryCutPriceSelection.minimumControlBudget_mono samples
    (AddressedMachineCutPrices.budget_mono rows fields) (selectionFee_mono rows fields samples)

theorem minimum_paid {n width : ℕ} (costs : Row n) (extra : ℕ)
    (samples : Fin (extra+1) → Output n) (positive : 1≤width)
    (fields : ∀ i, StoredBounded (get costs i) width) :
    (minimum costs width extra samples).1.charge ≤ selectionFee n width extra ∧
      (minimum costs width extra samples).2 ≤ budget n width extra := by
  let score := AddressedMachineCutPrices.scoreWithWork costs width
  have each (out : Output n) := AddressedMachineCutPrices.scoreWithWork_spec costs out positive fields
  have fits i : StoredBounded (score (samples i)).1.1 (n*(width+1)+1) ∧ (score (samples i)).1.2≤0 := by
    have exactPrice := (each (samples i)).1
    have chargeZero := (each (samples i)).2.1
    change StoredBounded (score (samples i)).1.1 _ ∧ (score (samples i)).1.2≤0
    rw [show (score (samples i)).1.1=(cutScore costs (samples i)).1 from by
      rw [← cutScore_control_value]
      exact exactPrice]
    exact ⟨(cutScore_charge costs _ positive fields).1,chargeZero.le⟩
  have sum := (BinaryCutPriceSelection.minimum_charge (fun out => (score out).1) extra samples (n*(width+1)+1) 0 fits).2
  have total : (BinaryCutPriceSelection.minimum (fun out => (score out).1) extra samples).charge≤
      selectionFee n width extra := by
    simpa only [selectionFee,Nat.mul_zero,Nat.zero_add,Nat.add_assoc,show 1+1=2 from rfl] using sum
  refine ⟨?_,?_⟩
  · simpa only [minimum,minimumWithControl_value] using total
  · exact minimumWithControl_paid score extra samples (fun a => (each a).2.2)
      ((BinaryNaturalOperations.size_le_self _).trans total)

open Polynomial in
theorem budget_eval (n width extra : Polynomial ℕ) (size : ℕ) :
    (budget n width extra).eval size = budget (n.eval size) (width.eval size) (extra.eval size) := by
  simp only [budget,selectionFee,BinaryCutPriceSelection.minimumControlBudget_eval,
    AddressedMachineCutPrices.budget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.MachineSamplePriceFold
