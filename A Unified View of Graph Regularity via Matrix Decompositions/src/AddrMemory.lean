import AddrInstall
namespace GraphRegularity.Gate.Addr
open Machine
variable {n : ℕ}
def headX (d : Data n) := (0:ℚ)::1::(row d.u ++ (row (fun i => d.x (false,i)) ++
  row (fun i => d.x (true,i))))
def headY (d : Data n) := headX d ++ (row (fun i => d.y (false,i)) ++ row (fun i => d.y (true,i)))
theorem lengthX (d : Data n) : (headX d).length = 2+3*n := by
  simp [headX,row]; omega
theorem lengthY (d : Data n) : (headY d).length = 2+5*n := by
  simp [headY,lengthX,row]; omega
theorem lengthV (w : ℕ) (v : VecQ n) : (vector w v).length = 2*n*(w+1) := by
  simp [vector,vcode,row]
  ring
theorem matrixCode (w : ℕ) (M : MatrixQ n) :
    mcode w M = table w ((List.finRange n).flatMap fun i => row (fun j => M (i,j))) := by
  simp only [mcode,pieces,vcode,table,List.flatMap_def, List.map_flatten,List.flatten_flatten,
    List.map_map,Function.comp_def]
theorem lengthM (w : ℕ) (M : MatrixQ n) : (mcode w M).length = n*n*(w+1) := by
  rw [matrixCode,table_length]
  have z (xs : List (Fin n)) :
      (xs.flatMap fun i => row (fun j => M (i,j))).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,add_comm]
      simp [row]
  rw [z,List.length_finRange]
theorem formatX (w : ℕ) (d : Data n) :
    table w (cells d) = table w (headX d) ++ (vector w d.y ++ mcode w d.M) := by
  rw [matrixCode]
  simp only [cells,headX,rows,vector,vcode,table,List.flatMap_cons,List.flatMap_append,
    List.flatMap_map,List.append_assoc,List.nil_append,List.flatMap_nil]
theorem formatY (w : ℕ) (d : Data n) :
    table w (cells d) = table w (headY d) ++ (mcode w d.M ++ []) := by
  rw [formatX]
  simp [headY,vector,vcode,table]
end GraphRegularity.Gate.Addr
