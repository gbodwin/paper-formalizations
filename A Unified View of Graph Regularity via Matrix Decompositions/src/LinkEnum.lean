import LinkSides
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Exhaust
def emit (ts : List Tape) := ts.flatMap Gate.row
def block (i : ℕ) := emit (strings i)
def grow (b : Bool) (ts : List Tape) := emit (ts.map fun t => b::t)
theorem unfoldBlock (i : ℕ) : block (i+1)=grow true (strings i)++grow false (strings i) := by
  rw [block,strings,emit,List.flatMap_append];rfl
theorem blockEq (n : ℕ) : block n=Pool.input (Key.vs n) (TableRun.allSides (Key.vs n)) := by
  have h := words (Key.vs n) (List.nodup_finRange _)
  rw [show (Key.vs n).length=n by simp [Key.vs]] at h
  simp only [block,←h,emit,Pool.input,TableRun.allSides,←List.map_reverse,List.flatMap_map,
    word]
theorem growLen (b : Bool) (ts : List Tape) :
    (grow b ts).length=ts.length+(emit ts).length := by
  induction ts with
  | nil => rfl
  | cons a t ih =>
    simp only [grow,emit,List.map_cons,List.flatMap_cons,List.length_append,Gate.row,
      List.length_map,List.length_cons,List.length_nil] at *
    omega
theorem total (i : ℕ) : (strings i).length=2^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [strings,ih,pow_succ,mul_two]
def span (i : ℕ) := 2^i*(i+1)
theorem blockLen (i : ℕ) : (block i).length=span i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [unfoldBlock,List.length_append,growLen,growLen,total,←block,ih,span,span,pow_succ]
    ring
end Exhaust
end GraphRegularity.Gate.Trial.Handoff
