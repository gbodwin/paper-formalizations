import DirectedFlowCutGap.SequentialMaskRead
import DirectedFlowCutGap.TypedFrameFields

/-! Link the sequential reader to the mask fields of the packed solver.
Size is the stored row lengths, number of row references and counter width. -/
namespace DirectedFlowCutGap.SequentialMaskBridge
open BinaryArithmetic (Bits value)
open RetainedGridState (Flags PairFlags)
open SequentialMaskRead (exactRead grid bound gridBound exact_spec grid_spec Square)
open SequentialResultScan (budget step)
open Polynomial

def extent (data : List Bits) (dim : Bits) : ℕ :=
  data.length + (data.map List.length).sum + dim.length

theorem all_inputs : ∃ p : Polynomial ℕ, ∀ data dim,
    ((grid data dim).1 = some data ↔ Square data (value dim)) ∧
    ((grid data dim).1 = none ↔ ¬ Square data (value dim)) ∧
    (grid data dim).2 ≤ p.eval (extent data dim) := by
  refine ⟨gridBound X X,fun data dim => ?_⟩
  have ev (x : ℕ) : (gridBound X X).eval x = gridBound x x := by
    simp only [gridBound,bound,budget,step,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  rw [ev]
  refine grid_spec data dim (by unfold extent; omega) ?_ (by unfold extent; omega)
  intro row mem
  have h := List.single_le_sum (fun x _ => Nat.zero_le x) row.length
    (List.mem_map_of_mem (f:=List.length) mem)
  unfold extent
  omega

theorem word {n : ℕ} (xs : Flags n) :
    (exactRead xs.toList n.bits).1 = some (TypedFrameFields.word xs).1 ∧
    (exactRead xs.toList n.bits).2 ≤ bound n n.size := by
  have fits : n.bits.length ≤ n.size := (Nat.size_eq_bits_len n).le
  obtain ⟨eq,paid⟩ := exact_spec xs.toList n.bits (Vector.length_toList ..).le fits
  have dim : value n.bits = n := by
    rw [← BinaryNaturalView.encode_bits,BinaryNaturalView.encode_value]
  rw [Vector.length_toList,dim,ite_eq_left rfl] at eq
  rw [(TypedFrameFields.word_spec xs le_rfl).1]
  exact ⟨eq,paid⟩

theorem matrix {n : ℕ} (xs : PairFlags n) :
    let data := xs.toList.map Vector.toList
    (grid data n.bits).1 = some (TypedFrameFields.grid xs).1 ∧
    (grid data n.bits).2 ≤ gridBound n n.size := by
  let data := xs.toList.map Vector.toList
  have dim : value n.bits = n := by
    rw [← BinaryNaturalView.encode_bits,BinaryNaturalView.encode_value]
  have height : data.length = n := by simp only [data,List.length_map,Vector.length_toList]
  have stored (row) (h : row ∈ data) : row.length = n := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact Vector.length_toList ..
  obtain ⟨yes,_,paid⟩ := grid_spec data n.bits height.le (fun row h => (stored row h).le)
    (Nat.size_eq_bits_len n).le
  have good : Square data (value n.bits) := by rw [dim]; exact ⟨height,stored⟩
  dsimp only
  rw [(TypedFrameFields.grid_spec xs le_rfl).1]
  exact ⟨yes.mpr good,paid⟩

end DirectedFlowCutGap.SequentialMaskBridge
