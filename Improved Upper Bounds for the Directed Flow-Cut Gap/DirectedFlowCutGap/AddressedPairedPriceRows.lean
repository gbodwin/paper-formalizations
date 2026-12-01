import DirectedFlowCutGap.AddressedPairedScore
import DirectedFlowCutGap.MachinePairedRowSearch

/-! The addressed mask reader supplies the exact price rows consumed by the
machine. Infeasible and invalid outcomes have the empty zero-price row. -/
namespace DirectedFlowCutGap.AddressedPairedPriceRows

open BinaryRational (Fraction StoredBounded zero)
open BinaryFractionalRows (Row get)
open EncodedEdgeLineInput (lineSize)
open MachinePairedRowSearch (Fits Reader)

def vertex {n : ℕ} (costs : Row n) : Reader (EncodedVertexSolver.Output n)
  | .cut mask =>
    match AddressedCutPrices.maskFields costs mask with
    | none => (none,4)
    | some (fields,work) => (some fields,work+4)
  | .invalid | .infeasible _ => (some [],4)

theorem vertex_fits {n width : ℕ} (costs : Row n) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    Fits (vertex costs) (AddressedPairedScore.vertexScore costs) n width 4 := by
  intro output
  cases output with
  | invalid | infeasible _ =>
    refine ⟨[],rfl,rfl,?_,Nat.zero_le _,?_⟩
    · exact Nat.le_refl 4
    · simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cut mask =>
    obtain ⟨work,_,read⟩ := AddressedCutPrices.maskFields_spec costs mask stored
    let row := BinaryCutPriceSelection.fields costs mask
    have length : row.length = n := by simp [row,BinaryCutPriceSelection.fields]
    refine ⟨row,?_,?_,?_,length.le,?_⟩
    · simp only [vertex,read,row]
    · simp only [AddressedPairedScore.vertexScore,AddressedCutPrices.cutScore,read,row]
    · simp only [vertex,read,AddressedPairedScore.vertexScore,AddressedCutPrices.cutScore]
      omega
    · intro field found
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
      split
      · exact stored i
      · exact ⟨by simp [zero],by simpa [zero] using positive⟩

def edge {n : ℕ} (costs : Row (lineSize n)) : Reader (EncodedEdgeSolver.Output n)
  | .cut mask =>
    let line := BinaryEdgeProjection.toLine mask
    let read := vertex costs (.cut line.1)
    (read.1,read.2+line.2+2)
  | .invalid | .infeasible _ => (some [],4)

theorem edge_fits {n width : ℕ} (costs : Row (lineSize n)) (positive : 1 ≤ width)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    Fits (edge costs) (AddressedPairedScore.edgeScore costs) (lineSize n) width 4 := by
  intro output
  cases output with
  | invalid | infeasible _ =>
    refine ⟨[],rfl,rfl,?_,Nat.zero_le _,?_⟩
    · exact Nat.le_add_left 4 2
    · simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cut mask =>
    let line := BinaryEdgeProjection.toLine mask
    obtain ⟨row,found,exactScore,paid,shape,widths⟩ := vertex_fits costs positive stored (.cut line.1)
    refine ⟨row,found,exactScore,?_,shape,widths⟩
    change (vertex costs (.cut line.1)).2+line.2+2 ≤
      (AddressedPairedScore.vertexScore costs (.cut line.1)).2+ (line.2+2)+4
    omega

end DirectedFlowCutGap.AddressedPairedPriceRows
