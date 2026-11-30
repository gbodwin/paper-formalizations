import DirectedFlowCutGap.DirectBinaryEdgeWire
import DirectedFlowCutGap.BinaryFractionalWorkPolynomial

/-! Read the same canonical fractional plan using the existing measured
binary recurrence and its separately metered row decoder. -/
namespace DirectedFlowCutGap.AddressedBinaryPlan

open Polynomial BinaryRational
open PhysicalCoverAccess (Read)
open BinaryFractionalGuesses (Input solveInput)
open PhysicalSourceDispatch (input instructionPolynomial)
open PhysicalIntegerRoundingCost (eval_mono)
open DirectBinaryEdgeWire (read read_value read_solveInput_paid rowBudget)
open BinaryFractionalWorkPolynomial (envelope)

def run {n : ℕ} (D : Input n) : Read (PhysicalCoverReader.Plan n) :=
  let cover := solveInput D
  let decoded := read cover.1
  (some decoded.1,cover.2+decoded.2+8)

theorem run_value {n : ℕ} (D : Input n) :
    (run D).1=some (PhysicalCoverReader.plan (solveInput D).1) := by
  simp only [run,read_value]

private noncomputable def cap : Polynomial ℕ := 1+instructionPolynomial

noncomputable def budget : Polynomial ℕ := envelope+rowBudget X cap cap+8

set_option maxHeartbeats 650000 in
theorem run_polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (D : Input n),
    (run D).2≤p.eval (input D).length := by
  refine ⟨budget,?_⟩
  intro n D
  let W := (input D).length
  have parsed : (ChargedSourceAssembly.vertex (input D)).1=some ⟨n,D⟩ :=
    (ChargedSourceAssembly.vertex_value _).trans (EncodedVertexInput.parse_encode D)
  obtain ⟨size,demands,fields⟩ := ChargedSourceAssembly.vertex_dimensions parsed
  have fits (i : Fin n) : StoredBounded (BinaryFractionalRows.get D.costs i) W := by
    apply fields
    change D.costs[i.val] ∈ D.costs.toList
    have inside : i.val<D.costs.toList.length := by simp only [Vector.length_toList,i.isLt]
    simpa only [Vector.getElem_toList] using List.getElem_mem inside
  have solve := (BinaryFractionalGuessesBounds.solveInput_charge D fits).trans
    (BinaryFractionalWorkPolynomial.bound size demands (Nat.le_refl W))
  have decoded : (read (solveInput D).1).2≤rowBudget n (cap.eval W) (cap.eval W) := by
    simpa only [cap,eval_add,eval_one] using read_solveInput_paid D
  have lift : rowBudget n (cap.eval W) (cap.eval W)≤rowBudget W (cap.eval W) (cap.eval W) := by
    unfold rowBudget
    gcongr
  change (run D).2≤budget.eval W
  simp only [budget,rowBudget,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add solve (decoded.trans lift)) 8

end DirectedFlowCutGap.AddressedBinaryPlan
