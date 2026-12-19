import DirectedFlowCutGap.BinaryResultScan
import DirectedFlowCutGap.PairedFrameWrite

/-! Traverse masks by bounded binary reads and encode endpoints before
framing. Charges count abstract vector accesses, arithmetic and conses. -/
namespace DirectedFlowCutGap.TypedFrameFields
open RetainedGridState (Flags PairFlags)
open MeasuredPairedOutputCodec (Fields vertexFields edgeFields)
open BinaryResultScan (run budget)
open BinaryNaturalView (encode encode_bits encode_paid)
open BinaryArithmetic (Bits)
variable {n : ℕ}

def word (xs : Flags n) : Bits × ℕ := run xs (fun b => (b,2))

def grid (xs : PairFlags n) : List Bits × ℕ := run xs word

theorem word_spec (xs : Flags n) {w : ℕ} (fits : n.size ≤ w) :
    (word xs).1 = xs.toList ∧ (word xs).2 ≤ budget n w 2 := by
  simpa only [word,List.map_id] using BinaryResultScan.spec xs (fun b => (b,2)) id
    (cap:=2) (fun _ => ⟨rfl,le_rfl⟩) fits

theorem grid_spec (xs : PairFlags n) {w : ℕ} (fits : n.size ≤ w) :
    (grid xs).1 = xs.toList.map Vector.toList ∧
    (grid xs).2 ≤ budget n w (budget n w 2) :=
  BinaryResultScan.spec xs word Vector.toList (fun row => word_spec row fits) fits

def witness (a b : Fin n) : Fields × ℕ :=
  let l := encode a.val
  let r := encode b.val
  (⟨[false,true],[l.1,r.1]⟩,l.2+r.2+12)

def vertex : EncodedVertexSolver.Output n → Fields × ℕ
  | .cut mask =>
    let row := word mask
    (⟨[false,false],[row.1]⟩,row.2+12)
  | .infeasible (a,b) => witness a b
  | .invalid => (⟨[true,false],[]⟩,12)

def edge : EncodedEdgeSolver.Output n → Fields × ℕ
  | .cut mask =>
    let rows := grid mask
    (⟨[false,false],rows.1⟩,rows.2+12)
  | .infeasible (some (a,b)) => witness a b
  | .infeasible none => (⟨[true,false],[]⟩,12)
  | .invalid => (⟨[true,true],[]⟩,12)

def price {R : Type*} [Semiring R] (n : R) : R :=
  budget n n 2 + budget n n (budget n n 2) + 32*(n+1)^2 + 12

theorem encode_bound {a : ℕ} (h : a ≤ n) : (encode a).2 ≤ 16*(n+1)^2 :=
  (encode_paid a).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
    (Nat.add_le_add_right ((Nat.size_le.mpr Nat.lt_two_pow_self).trans h) 1) 2))

theorem witness_spec (a b : Fin n) :
    (witness a b).1 = ⟨[false,true],[a.val.bits,b.val.bits]⟩ ∧
    (witness a b).2 ≤ price n := by
  have l := encode_bound a.isLt.le
  have r := encode_bound b.isLt.le
  simp only [witness,encode_bits,price,true_and]
  omega

theorem vertex_spec (out : EncodedVertexSolver.Output n) :
    (vertex out).1 = vertexFields out ∧ (vertex out).2 ≤ price n := by
  cases out with
  | cut mask =>
    obtain ⟨eq,cost⟩ := word_spec mask (Nat.size_le.mpr Nat.lt_two_pow_self)
    simp only [vertex,vertexFields,eq,price,true_and]
    omega
  | infeasible p => exact witness_spec p.1 p.2
  | invalid => exact ⟨rfl,Nat.le_add_left ..⟩

theorem edge_spec (out : EncodedEdgeSolver.Output n) :
    (edge out).1 = edgeFields out ∧ (edge out).2 ≤ price n := by
  cases out with
  | cut mask =>
    obtain ⟨eq,cost⟩ := grid_spec mask (Nat.size_le.mpr Nat.lt_two_pow_self)
    simp only [edge,edgeFields,eq,price,true_and]
    omega
  | infeasible p =>
    cases p with
    | some p => exact witness_spec p.1 p.2
    | none => exact ⟨rfl,Nat.le_add_left ..⟩
  | invalid => exact ⟨rfl,Nat.le_add_left ..⟩

end DirectedFlowCutGap.TypedFrameFields
