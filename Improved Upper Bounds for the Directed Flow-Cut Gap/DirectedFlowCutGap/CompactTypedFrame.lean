import DirectedFlowCutGap.CompactCutWriter
import DirectedFlowCutGap.TypedFrameWrite

/-! Frame each typed solver result with the compact guarded interpreter. -/
namespace DirectedFlowCutGap.CompactTypedFrame
open BinaryArithmetic (Bits)
open MeasuredPairedOutputCodec (Fields vertexFields edgeFields)
open TypedFrameWrite (prepare extra prepare_spec)
open PairedFrameWrite (applySource)
open PairedFrameCodec (limit inputBits vertex_bound edge_bound)
open CompactCutWriter (dispatch budget dispatch_spec)
open TypedFrameFields (price)
open FamilyInputEncoding (write write_spec)
open Polynomial

def run (n : ℕ) (data : Fields × ℕ) (rest : Bits) :=
  applySource (dispatch n) (prepare n data rest)

def vertex {n : ℕ} (v : EncodedVertexSolver.Output n) (t : Bits) :=
  run n (TypedFrameFields.vertex v) t

def edge {n : ℕ} (e : EncodedEdgeSolver.Output n) (t : Bits) :=
  run n (TypedFrameFields.edge e) t

private theorem apply_ready {send : Bits → Option Bits × ℕ} {src : Bits × ℕ}
    {bits answer : Bits} {front back : ℕ} (eq : src.1 = bits)
    (priceCap : src.2 ≤ front) (h : (send bits).1 = some answer ∧ (send bits).2 ≤ back) :
    (applySource send src).1 = some answer ∧ (applySource send src).2 ≤ front + back + 8 := by
  simp only [applySource,eq]
  exact ⟨h.1,Nat.add_le_add_right (Nat.add_le_add priceCap h.2) 8⟩

attribute [local irreducible] dispatch budget prepare write in
private theorem transfer {n : ℕ} (rest : Bits) {data : Fields × ℕ} {fields : Fields}
    (typed : data.1 = fields ∧ data.2 ≤ price n)
    (fits : (inputBits n fields).length ≤ limit n) :
    (run n data rest).1 =
      some (PairedFrameMachine.frame n.bits fields.tag fields.rows ++ rest) ∧
    (run n data rest).2 ≤ 4*limit n + extra n + budget n + 8 := by
  let words := n.bits :: fields.tag :: fields.rows
  obtain ⟨eq,cost⟩ := prepare_spec rest typed
  obtain ⟨ready,fee⟩ := write_spec rest words
  obtain ⟨out,cap⟩ := dispatch_spec n.bits fields.tag fields.rows rest fits
  have priceBound : (write rest words).2 ≤ 4*limit n := by
    change (FamilyInputProgram.encode words).length ≤ limit n at fits
    rw [FamilyInputEncoding.length] at fits
    rw [fee]
    omega
  exact apply_ready (send:=dispatch n) (src:=prepare n data rest)
    (eq.trans ready) (cost.trans (Nat.add_le_add_right priceBound _)) ⟨out,cap⟩

attribute [local irreducible] dispatch budget run in
theorem both : ∃ p : Polynomial ℕ, ∀ n (rest : Bits),
    (∀ v : EncodedVertexSolver.Output n,
      (vertex v rest).1 = some (MeasuredPairedOutputCodec.vertex ⟨n,v,rest⟩).1 ∧
      (vertex v rest).2 ≤ p.eval n) ∧
    (∀ e : EncodedEdgeSolver.Output n,
      (edge e rest).1 = some (MeasuredPairedOutputCodec.edge ⟨n,e,rest⟩).1 ∧
      (edge e rest).2 ≤ p.eval n) := by
  obtain ⟨p,h⟩ := CompactCutWriter.polynomial
  refine ⟨4*limit X + extra X + p + 8,fun n rest => ?_⟩
  have ev : (4*limit X + extra X + p + 8).eval n = 4*limit n + extra n + budget n + 8 := by
    simp only [limit,extra,price,BinaryResultScan.budget,BinaryResultScan.step,h,
      eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
  rw [ev]
  constructor
  · intro v
    rw [MeasuredPairedOutputCodec.vertex_fields]
    exact transfer rest (TypedFrameFields.vertex_spec v) (vertex_bound v)
  · intro e
    rw [MeasuredPairedOutputCodec.edge_fields]
    exact transfer rest (TypedFrameFields.edge_spec e) (edge_bound e)

end DirectedFlowCutGap.CompactTypedFrame
