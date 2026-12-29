import TrialLine
import TrialFlat
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
open Select.Diagonal (line)
abbrev Cell := Box.Pair (Box.Pair Grid)
def cell : Box Cell Cell :=
  mark.route (fun (j,l,i,k,g) => ((j,l,g),(i,k))) (fun (j,l,g) (i,k) => ((i,k,g),(j,l))) ▷▷
  mark.route id (fun (i,k,g) (j,l) => (j,l,i,k,g))
def cellTime (n : ℕ) := Box.join (n+1) (n+1)
def singletonCode (p : Fin n × Fin n) := reply (entryMask p)
theorem codeEq (i j : Fin n) : singletonCode (i,j) = line i ++ line j := by
  simp [singletonCode,reply,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape,
    entryMask,line,eq_comm]
theorem cellT (i j : Fin n) (g : Grid) :
    cell.Runs (cellTime n) (j.val,n-(j.val+1),i.val,n-(i.val+1),g)
      (j.val,n-(j.val+1),i.val,n-(i.val+1),singletonCode (i,j)++g) := by
  rw [codeEq,List.append_assoc]
  unfold cell
  apply Box.Runs.seqT (y:=((i.val,n-(i.val+1),line j++g),j.val,n-(j.val+1)))
  · apply Box.wiring _ _ _ (i.val,n-(i.val+1)) (markT j g) <;> rfl
  · apply Box.wiring _ _ _ (j.val,n-(j.val+1)) (markT i (line j++g)) <;> rfl
def emitted (f : Fin n → Grid) (k : ℕ) (g : Grid) :=
  (((List.finRange n).take k).reverse.flatMap f) ++ g
theorem emittedSucc (f : Fin n → Grid) (j : Fin n) (g : Grid) :
    emitted f (j.val+1) g = f j ++ emitted f j.val g := by
  unfold emitted
  rw [List.take_succ_eq_append_getElem (by simp),List.reverse_append]
  simp
def lineCode (i : Fin n) := (List.finRange n).reverse.flatMap fun j => singletonCode (i,j)
theorem emitRow (i : Fin n) (g : Grid) :
    cell.sweep.Runs (Box.repeatTime n (cellTime n)) (n,i.val,n-(i.val+1),g)
      (n,i.val,n-(i.val+1),lineCode i++g) := by
  have t := Box.sweepT (P:=cell) (n:=n) (t:=cellTime n)
    (fun k => (i.val,n-(i.val+1),emitted (fun j => singletonCode (i,j)) k g))
    (fun j => by rw [emittedSucc];exact cellT i j _)
  simpa only [lineCode,emitted,List.take_zero,List.reverse_nil,List.flatMap_nil,List.nil_append,
    List.take_of_length_le (show (List.finRange n).length ≤ n by simp)] using! t
end GraphRegularity.Gate.Trial
