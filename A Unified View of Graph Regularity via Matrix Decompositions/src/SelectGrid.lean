import SelectCount
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
namespace Diagonal
inductive State where
  | row (i k t : ℕ) (a : Rows)
  | tail (i k t j : ℕ) (a : Rows)
  | head (i k t j : ℕ) (a : Rows)
  | done (n t : ℕ) (a : Rows)
def step : State → Option State
  | .row (i+1) k t a => some (.tail i k (t+2) 0 (none::a))
  | .row 0 k t a => some (.done k t a)
  | .tail i (k+1) t j a => some (.tail i k t (j+1) (some false::a))
  | .tail i 0 t j a => some (.head i (j+1) t 0 (some true::a))
  | .head (i+1) k t j a => some (.head i k t (j+1) (some false::a))
  | .head 0 k t j a => some (.row j k t a)
  | _ => none
def fill (i : ℕ) (a : Rows) := List.replicate i (some false) ++ a
theorem tailT (i k t j : ℕ) (a : Rows) :
    Within step (k+1) (.tail i k t j a)
      (.head i (k+j+1) t 0 (some true::fill k a)) := by
  induction k generalizing j a with
  | zero => simp only [Nat.zero_add]; exact .one rfl
  | succ k ih =>
    rw [Nat.succ_add k j,fill,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
theorem headT (i k t j : ℕ) (a : Rows) :
    Within step (i+1) (.head i k t j a) (.row (i+j) k t (fill i a)) := by
  induction i generalizing j a with
  | zero => simp only [Nat.zero_add];exact .one rfl
  | succ i ih =>
    rw [Nat.succ_add i j,fill,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
def line (i : Fin n) := Occ.Stack.row ((List.finRange n).map (fun j => decide (i=j)))
theorem row_eq (i : Fin n) (a : Rows) :
    line i ++ a = fill i.val (some true::fill (n-(i.val+1)) (none::a)) := by
  have eq : (List.finRange n).map (fun j => decide (i=j)) =
      List.replicate i.val false ++ true::List.replicate (n-(i.val+1)) false := by
    apply List.ext_getElem
    · simp;omega
    · intro j hj hj'
      by_cases h : j < i.val
      · rw [List.getElem_append_left (by simp [h])]
        simp [Fin.ext_iff,ne_of_gt h]
      · rw [List.getElem_append_right (by simp;omega)]
        by_cases t : i.val = j
        · simp [t,Fin.ext_iff]
        · simp [Fin.ext_iff,t,List.getElem_cons,show j-i.val ≠ 0 by omega]
  simp [line,Occ.Stack.row,eq,fill,List.append_assoc]
def rest (n i : ℕ) := ((List.finRange n).drop i).flatMap line
theorem rowT (n i : ℕ) (h : i ≤ n) :
    Within step (i*(n+2)) (.row i (n-i) (2*(n-i)) (rest n i)) (.row 0 n (2*n) (rest n 0)) := by
  induction i with
  | zero => simp only [zero_mul,Nat.sub_zero];exact .exactT (.refl _)
  | succ i ih =>
    let k := n-(i+1)
    have v := tailT i k (2*k+2) 0 (none::rest n (i+1))
    have u := headT i (k+1) (2*k+2) 0 (some true::fill k (none::rest n (i+1)))
    have e : rest n i = fill i (some true::fill k (none::rest n (i+1))) := by
      have hi : i < (List.finRange n).length := by simp;omega
      unfold rest
      rw [← List.getElem_cons_drop hi,List.flatMap_cons,row_eq]
      simp [k]
    have t := ih (by omega)
    rw [e,show n-i=k+1 by unfold k;omega,show 2*(k+1)=2*k+2 by omega] at t
    rw [Nat.succ_mul,show i*(n+2)+(n+2)=k+1+(i+1)+1+i*(n+2) by unfold k;omega]
    exact (Within.cons (f:=step) (x:=.row (i+1) k (2*k) (rest n (i+1))) rfl (v.trans u)).trans t
theorem generate (n : ℕ) :
    Within step (n*(n+2)+1) (.row n 0 0 []) (.done n (2*n) (Pack.grid n)) := by
  have g := rowT n n le_rfl
  have eq : rest n 0 = Pack.grid n := by
    simp [rest,Pack.grid,eqGrid,Occ.Stack.tape,Occ.Stack.inputRows,Occ.Stack.bits,List.flatMap_map,
      Occ.discrete]
    rfl
  rw [eq,show rest n n=[] by simp [rest,List.drop_eq_nil_of_le],Nat.sub_self,mul_zero] at g
  exact g.trans (.one rfl)
end Diagonal
end GraphRegularity.Gate.Select
