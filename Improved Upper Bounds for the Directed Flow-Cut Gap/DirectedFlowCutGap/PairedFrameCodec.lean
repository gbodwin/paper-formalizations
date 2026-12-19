import DirectedFlowCutGap.MeasuredPairedOutputCodec
import DirectedFlowCutGap.PairedFrameStream

/-! The original output codecs on the frame machine. The literal input
consists of the dimension word, tag, and raw data words in the marked
family format. Only this prefix is requested. The bound includes the
terminal attempt and collecting the output and the unread tape. -/
namespace DirectedFlowCutGap.PairedFrameCodec
open BinaryArithmetic (Bits)
open RetainedGridState (Flags PairFlags)
open MeasuredPairedOutputCodec (vertexFields edgeFields Fields)
open PairedFrameStream (execute budget gas size)
open FamilyInputProgram (encode bits)
open Polynomial

def limit {R : Type*} [Semiring R] (n : R) := 2*n*n+6*n+13

def inputBits (n : ℕ) (fields : Fields) := encode (n.bits :: fields.tag :: fields.rows)

private theorem width (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem grid_length {n : ℕ} (xs : List (Flags n)) :
    bits (xs.map Vector.toList) = xs.length*n := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    simp [bits,ih,Nat.add_mul,Nat.add_comm]

theorem vertex_bound {n : ℕ} (out : EncodedVertexSolver.Output n) :
    (inputBits n (vertexFields out)).length ≤ limit n := by
  have hn := width n
  cases out with
  | infeasible uv =>
    obtain ⟨u,v⟩ := uv
    have hu := (width u.val).trans u.isLt.le
    have hv := (width v.val).trans v.isLt.le
    simp only [inputBits,vertexFields,size,bits,List.length_cons,List.length_nil,limit]
    omega
  | cut mask =>
    simp only [inputBits,vertexFields,size,bits,List.length_cons,List.length_nil,
      Vector.length_toList,limit]
    omega
  | invalid =>
    simp only [inputBits,vertexFields,size,bits,List.length_cons,List.length_nil,limit]
    omega

theorem edge_bound {n : ℕ} (out : EncodedEdgeSolver.Output n) :
    (inputBits n (edgeFields out)).length ≤ limit n := by
  have hn := width n
  cases out with
  | infeasible opt =>
    cases opt with
    | some uv => exact vertex_bound (.infeasible uv)
    | none => exact vertex_bound (n:=n) .invalid
  | cut mask =>
    simp only [inputBits,edgeFields,size,bits,List.length_cons,List.length_nil,List.length_map,
      grid_length,Vector.length_toList,limit,Nat.mul_assoc]
    omega
  | invalid =>
    simp only [inputBits,edgeFields,size,bits,List.length_cons,List.length_nil,limit]
    omega

noncomputable def cost : Polynomial ℕ := budget (limit X)

theorem cost_bound {k n : ℕ} (h : k ≤ limit n) : budget k ≤ cost.eval n := by
  have ev : cost.eval n = budget (limit n) := by
    simp only [cost,budget,AddressedWordOutput.budget,gas,limit,eval_add,eval_mul,eval_pow,
      eval_X,eval_ofNat,eval_one]
  rw [ev]
  unfold budget AddressedWordOutput.budget gas
  gcongr

/-- A solver or caller that supplies the marked fields can reserve using
the dimension alone. The machine never inspects the length of the tape. -/
def run (n : ℕ) (source : Bits) := execute (limit n) source

private theorem run_spec (n : ℕ) (fields : Fields) (rest : Bits)
    (h : (inputBits n fields).length ≤ limit n) :
    let actual := run n (inputBits n fields ++ rest)
    actual.1 = some (PairedFrameMachine.frame n.bits fields.tag fields.rows,rest) ∧
      actual.2 ≤ cost.eval n := by
  obtain ⟨q,out,exec,halt,pc,suffix,paid⟩ :=
    PairedFrameStream.terminal n.bits fields.tag fields.rows rest
  have gasEnough : gas (inputBits n fields).length ≤ gas (limit n) := by unfold gas; gcongr
  have spec := AddressedWordOutput.observe_spec exec halt pc suffix paid
    ((PairedFrameStream.enough _ _ _).trans gasEnough) h
    ((PairedFrameStream.shorter _ _ _).trans h)
  exact ⟨spec.1,spec.2.trans (cost_bound le_rfl)⟩

def join (r : Option (Bits × Bits)) := r.map (fun output => output.1 ++ output.2)

theorem vertex_exact {n : ℕ} (out : EncodedVertexSolver.Output n) (rest : Bits) :
    let actual := run n (inputBits n (vertexFields out) ++ rest)
    join actual.1 = some (MeasuredPairedOutputCodec.vertex ⟨n,out,rest⟩).1 ∧
      actual.1.map Prod.snd = some rest ∧ actual.2 ≤ cost.eval n := by
  obtain ⟨eq,paid⟩ := run_spec n _ rest (vertex_bound out)
  dsimp only
  rw [eq,MeasuredPairedOutputCodec.vertex_fields]
  exact ⟨rfl,rfl,paid⟩

theorem edge_exact {n : ℕ} (out : EncodedEdgeSolver.Output n) (rest : Bits) :
    let actual := run n (inputBits n (edgeFields out) ++ rest)
    join actual.1 = some (MeasuredPairedOutputCodec.edge ⟨n,out,rest⟩).1 ∧
      actual.1.map Prod.snd = some rest ∧ actual.2 ≤ cost.eval n := by
  obtain ⟨eq,paid⟩ := run_spec n _ rest (edge_bound out)
  dsimp only
  rw [eq,MeasuredPairedOutputCodec.edge_fields]
  exact ⟨rfl,rfl,paid⟩

end DirectedFlowCutGap.PairedFrameCodec
