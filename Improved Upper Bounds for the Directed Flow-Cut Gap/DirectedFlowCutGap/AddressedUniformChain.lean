import DirectedFlowCutGap.BinaryUniformChainControl
import DirectedFlowCutGap.AddressedClosedBooleanMatrix

/-! Use the addressed original adjacency while assembling the uniform
chain, with the existing binary count and clone-label readers. -/
namespace DirectedFlowCutGap.AddressedUniformChain

open EncodedUnitCostReplication (Input cloneList)
open EncodedUniformChain (Chain materializeWith)
open RawNonnegativeRational (Code)
open AddressedClosedBooleanMatrix (pack read packBudget readBudget)
open BinaryUniformChainControl (materializeWithAdjacency closedBudgetWithAdjacency)

def materialize {n : ℕ} (P : Input n) (average : Code) (k : Vector ℕ n) (level : ℕ) : Chain k × ℕ :=
  let stored := pack P.adjacency []
  materializeWithAdjacency (read stored.1) stored.2 average k level

private def materializeRetained {n : ℕ} (P : Input n) (average : Code) (k : Vector ℕ n) (level : ℕ) :
    Chain k × ℕ :=
  let stored := AddressedClosedBooleanMatrix.packRetained P.adjacency []
  materializeWithAdjacency (AddressedClosedBooleanMatrix.readRetained stored.1) stored.2 average k level

@[csimp] theorem materialize_compiler_eq : @materialize = @materializeRetained := by
  funext n P average k level
  have matrix : AddressedClosedBooleanMatrix.readRetained (m := n) (AddressedClosedBooleanMatrix.packRetained P.adjacency []).1 =
      read (m := n) (pack P.adjacency []).1 := by
    funext s t
    exact AddressedClosedBooleanMatrix.readRetained_pack P.adjacency [] s t
  simp only [materialize,materializeRetained,matrix,AddressedClosedBooleanMatrix.packRetained_fee]

theorem materialize_value {n : ℕ} (P : Input n) (average : Code) (k : Vector ℕ n) (level : ℕ) :
    (materialize P average k level).1=materializeWith P average k level :=
  BinaryUniformChainControl.materializeWithAdjacency_value P _ _
    (AddressedClosedBooleanMatrix.read_value P.adjacency []) average k level

def budget {R : Type*} [Semiring R] (B : R) : R := closedBudgetWithAdjacency B (packBudget B) (readBudget B)

theorem materialize_paid {n B : ℕ} (P : Input n) (average : Code) (k : Vector ℕ n) (level : ℕ)
    (base : n ≤ B) (expanded : (cloneList k).length ≤ B) :
    (materialize P average k level).2 ≤ budget B :=
  BinaryUniformChainControl.materializeWithAdjacency_paid _
    ((AddressedClosedBooleanMatrix.pack_paid P.adjacency []).trans (AddressedClosedBooleanMatrix.packBudget_mono base))
    (fun u v => (AddressedClosedBooleanMatrix.read_paid P.adjacency [] u v).trans
      (AddressedClosedBooleanMatrix.readBudget_mono base)) average k level base expanded

theorem budget_mono {m n : ℕ} (fit : m ≤ n) : budget m ≤ budget n :=
  BinaryUniformChainControl.closedBudgetWithAdjacency_mono fit
    (AddressedClosedBooleanMatrix.packBudget_mono fit) (AddressedClosedBooleanMatrix.readBudget_mono fit)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,BinaryUniformChainControl.closedBudgetWithAdjacency_eval,
    AddressedClosedBooleanMatrix.packBudget_eval,AddressedClosedBooleanMatrix.readBudget_eval]

end DirectedFlowCutGap.AddressedUniformChain
