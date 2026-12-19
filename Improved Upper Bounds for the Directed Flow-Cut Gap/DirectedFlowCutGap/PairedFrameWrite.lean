import DirectedFlowCutGap.PairedFrameAddressed
import DirectedFlowCutGap.FamilyInputEncoding

/-! Attach the raw result words to the random tape with the existing
measured list writer. The charge starts at the list of fields, so this
does not charge for conversion of typed arrays to lists. -/
namespace DirectedFlowCutGap.PairedFrameWrite
open BinaryArithmetic (Bits)
open MeasuredPairedOutputCodec (Fields edgeFields vertexFields)
open PairedFrameCodec (inputBits limit vertex_bound edge_bound)
open PairedFrameAddressed (dispatch dispatch_spec budget)
open FamilyInputEncoding (write write_spec)
open Polynomial

def applySource (send : Bits → Option Bits × ℕ) (src : Bits × ℕ) : Option Bits × ℕ :=
  let output := send src.1
  (output.1,src.2+output.2+8)

def run (n : ℕ) (fields : Fields) (rest : Bits) :=
  applySource (dispatch n) (write rest (n.bits::fields.tag::fields.rows))

private theorem apply_spec {send : Bits → Option Bits × ℕ} {src : Bits × ℕ} {b : Bits}
    {n q : ℕ} {out : Option Bits} (bytes : src.1 = b) (bound : src.2 ≤ n)
    (spec : (send b).1 = out ∧ (send b).2 ≤ q) :
    (applySource send src).1 = out ∧ (applySource send src).2 ≤ n+q+8 := by
  simp only [applySource,bytes]
  exact ⟨spec.1,Nat.add_le_add_right (Nat.add_le_add bound spec.2) 8⟩

private theorem price (words : List Bits) (rest : Bits) (N : ℕ)
    (fits : (FamilyInputProgram.encode words).length ≤ N) : (write rest words).2 ≤ 4*N := by
  rw [FamilyInputEncoding.length] at fits
  rw [(write_spec rest words).2]
  omega

attribute [local irreducible] dispatch budget write in
theorem run_spec {n : ℕ} (fields : Fields) (rest : Bits)
    (fits : (inputBits n fields).length ≤ limit n) :
    (run n fields rest).1 = some (PairedFrameMachine.frame n.bits fields.tag fields.rows ++ rest) ∧
      (run n fields rest).2 ≤ 4*limit n + budget n + 8 := by
  let words := n.bits::fields.tag::fields.rows
  exact apply_spec (send:=dispatch n) (write_spec rest words).1 (price words rest _ fits)
    (dispatch_spec (n:=n) n.bits fields.tag fields.rows rest fits)

def vertex {n : ℕ} (out : EncodedVertexSolver.Output n) (rest : Bits) :=
  run n (vertexFields out) rest

def edge {n : ℕ} (out : EncodedEdgeSolver.Output n) (rest : Bits) :=
  run n (edgeFields out) rest

attribute [local irreducible] dispatch budget write run in
theorem both : ∃ p : Polynomial ℕ, ∀ n (tape : Bits),
    (∀ out : EncodedVertexSolver.Output n,
      (vertex out tape).1 = some (MeasuredPairedOutputCodec.vertex ⟨n,out,tape⟩).1 ∧
      (vertex out tape).2 ≤ p.eval n) ∧
    (∀ out : EncodedEdgeSolver.Output n,
      (edge out tape).1 = some (MeasuredPairedOutputCodec.edge ⟨n,out,tape⟩).1 ∧
      (edge out tape).2 ≤ p.eval n) := by
  obtain ⟨p,eq⟩ := PairedFrameAddressed.polynomial
  refine ⟨4*limit X + p + 8,fun n tape => ?_⟩
  have ev : (4*limit X + p + 8).eval n = 4*limit n + budget n + 8 := by
    simp only [limit,eval_add,eval_mul,eval_X,eval_ofNat,eq]
  rw [ev]
  constructor
  · intro out
    rw [MeasuredPairedOutputCodec.vertex_fields]
    exact run_spec (n:=n) (vertexFields out) tape (vertex_bound out)
  · intro out
    rw [MeasuredPairedOutputCodec.edge_fields]
    exact run_spec (n:=n) (edgeFields out) tape (edge_bound out)

end DirectedFlowCutGap.PairedFrameWrite
