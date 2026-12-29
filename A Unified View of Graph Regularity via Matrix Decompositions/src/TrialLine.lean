import TrialSweep
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
open Select.Diagonal (line row_eq)
inductive Mark where
  | tail (i k a : ℕ) (g : Grid)
  | head (i k a : ℕ) (g : Grid)
  | done (i k : ℕ) (g : Grid)
def mark : Box (Box.Pair Grid) (Box.Pair Grid) where
  S := Mark
  start x := .tail x.1 x.2.1 0 (none::x.2.2)
  step
    | .tail i (k+1) a g => some (.tail i k (a+1) (some false::g))
    | .tail i 0 a g => some (.head i a 0 (some true::g))
    | .head (i+1) k a g => some (.head i k (a+1) (some false::g))
    | .head 0 k a g => some (.done a k g)
    | _ => none
  out
    | .done i k g => some (i,k,g)
    | _ => none
theorem tailT (i k a : ℕ) (g : Grid) :
    Within mark.step (k+1) (Mark.tail i k a g)
      (.head i (k+a) 0 (some true::Select.Diagonal.fill k g)) := by
  induction k generalizing a g with
  | zero => rw [zero_add a];exact .one rfl
  | succ k ih =>
    rw [Nat.succ_add k a,Select.Diagonal.fill,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
theorem headT (i k a : ℕ) (g : Grid) :
    Within mark.step (i+1) (Mark.head i k a g)
      (.done (i+a) k (Select.Diagonal.fill i g)) := by
  induction i generalizing a g with
  | zero => rw [zero_add a];exact .one rfl
  | succ i ih =>
    rw [Nat.succ_add i a,Select.Diagonal.fill,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
theorem markT (i : Fin n) (g : Grid) :
    mark.Runs (n+1) (i.val,n-(i.val+1),g) (i.val,n-(i.val+1),line i++g) := by
  let k := n-(i.val+1)
  have t := tailT i.val k 0 (none::g)
  have l := headT i.val k 0 (some true::Select.Diagonal.fill k (none::g))
  rw [Select.Diagonal.row_eq,show n+1=k+1+(i.val+1) by omega]
  exact ⟨_,t.trans l,rfl,rfl⟩
end GraphRegularity.Gate.Trial
