import DirectedFlowCutGap.TypedFrameFields

/-! Measured path from typed solver output to a suffix-preserving frame.
The dimension, tag, mask entries and witness endpoints are all charged. -/
namespace DirectedFlowCutGap.TypedFrameWrite
open BinaryArithmetic (Bits)
open MeasuredPairedOutputCodec (Fields vertexFields edgeFields)
open PairedFrameAddressed (dispatch)
open PairedFrameWrite (applySource)
open FamilyInputEncoding (write)
open BinaryNaturalView (encode)
open TypedFrameFields (price)
open Polynomial

def prepare (n : ℕ) (fields : Fields × ℕ) (rest : Bits) : Bits × ℕ :=
  let dim := encode n
  let src := write rest (dim.1::fields.1.tag::fields.1.rows)
  (src.1,dim.2+fields.2+src.2+8)

def run (n : ℕ) (fields : Fields × ℕ) (rest : Bits) :=
  applySource (dispatch n) (prepare n fields rest)

def vertex {n : ℕ} (out : EncodedVertexSolver.Output n) (rest : Bits) :=
  run n (TypedFrameFields.vertex out) rest

def edge {n : ℕ} (out : EncodedEdgeSolver.Output n) (rest : Bits) :=
  run n (TypedFrameFields.edge out) rest

def extra {R : Type*} [Semiring R] (n : R) : R := 16*(n+1)^2 + price n + 8

private theorem lift_charge {send : Bits → Option Bits × ℕ} {src old : Bits × ℕ}
    {fee more : ℕ} {result : Bits}
    (bridge : src.1 = old.1 ∧ src.2 ≤ old.2 + more)
    (base : (applySource send old).1 = some result ∧ (applySource send old).2 ≤ fee) :
    (applySource send src).1 = some result ∧ (applySource send src).2 ≤ fee + more := by
  simp only [applySource,bridge.1] at base ⊢
  exact ⟨base.1,by omega⟩

theorem prepare_spec {n : ℕ} (rest : Bits) {data : Fields × ℕ} {fields : Fields}
    (typed : data.1 = fields ∧ data.2 ≤ price n) :
    (prepare n data rest).1 = (write rest (n.bits::fields.tag::fields.rows)).1 ∧
    (prepare n data rest).2 ≤ (write rest (n.bits::fields.tag::fields.rows)).2 + extra n := by
  have dim := TypedFrameFields.encode_bound (a:=n) (n:=n) le_rfl
  simp only [prepare,typed.1,BinaryNaturalView.encode_bits,extra]
  exact ⟨trivial,by omega⟩

attribute [local irreducible] dispatch write in
theorem transfer {n : ℕ} {rest : Bits} {data : Fields × ℕ} {fields : Fields}
    {result : Bits} {fee : ℕ}
    (typed : data.1 = fields ∧ data.2 ≤ price n)
    (base : (PairedFrameWrite.run n fields rest).1 = some result ∧
      (PairedFrameWrite.run n fields rest).2 ≤ fee) :
    (run n data rest).1 = some result ∧ (run n data rest).2 ≤ fee + extra n := by
  exact lift_charge (send:=dispatch n) (fee:=fee) (result:=result)
    (prepare_spec rest typed) base

attribute [local irreducible] dispatch write run PairedFrameWrite.run in
theorem both : ∃ p : Polynomial ℕ, ∀ n (tape : Bits),
    (∀ out : EncodedVertexSolver.Output n,
      (vertex out tape).1 = some (MeasuredPairedOutputCodec.vertex ⟨n,out,tape⟩).1 ∧
      (vertex out tape).2 ≤ p.eval n) ∧
    (∀ out : EncodedEdgeSolver.Output n,
      (edge out tape).1 = some (MeasuredPairedOutputCodec.edge ⟨n,out,tape⟩).1 ∧
      (edge out tape).2 ≤ p.eval n) := by
  obtain ⟨p,h⟩ := PairedFrameWrite.both
  refine ⟨p + extra X,fun n tape => ?_⟩
  have ev : (p + extra X).eval n = p.eval n + extra n := by
    simp only [extra,price,BinaryResultScan.budget,BinaryResultScan.step,
      eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
  rw [ev]
  constructor
  · intro out
    exact transfer (n:=n) (rest:=tape) (data:=TypedFrameFields.vertex out)
      (fields:=vertexFields out) (fee:=p.eval n)
      (result:=(MeasuredPairedOutputCodec.vertex ⟨n,out,tape⟩).1)
      (TypedFrameFields.vertex_spec out) ((h n tape).1 out)
  · intro out
    exact transfer (n:=n) (rest:=tape) (data:=TypedFrameFields.edge out)
      (fields:=edgeFields out) (fee:=p.eval n)
      (result:=(MeasuredPairedOutputCodec.edge ⟨n,out,tape⟩).1)
      (TypedFrameFields.edge_spec out) ((h n tape).2 out)

end DirectedFlowCutGap.TypedFrameWrite
