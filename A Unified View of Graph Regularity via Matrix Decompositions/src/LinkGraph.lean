import TrialRuntime
import TreeSixteen
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
inductive Edge where
  | read (m : Store) (a : Tape)
  | skip (m : Store) (a : Tape)
  | flip (a b : Tape)
  | done (b : Tape)
def graph : Box Store Tape where
  S := Edge
  start m := .read m []
  step
    | .read (.inr (x,_)::m) a => some (.skip m (x::a))
    | .skip (.inr _::m) a => some (.skip m a)
    | .skip (.inl _::m) a => some (.read m a)
    | .read [] a => some (.flip a [])
    | .flip (x::a) b => some (.flip a (x::b))
    | .flip [] b => some (.done b)
    | _ => none
  out
    | .done b => some b
    | _ => none
theorem skipT (k x y : ℕ) (z : Bool) (m : Store) (a : Tape) :
    Within graph.step (k+1) (Edge.skip (digits k x y ++ .inl z::m) a) (.read m a) := by
  induction k generalizing x y with
  | zero => exact .one rfl
  | succ k ih => exact .cons rfl (ih _ _)
def bitQ (b : Bool) : ℚ := if b then 1 else 0
theorem edgeT (h : 0 < w) (b : Bool) (m : Store) (a : Tape) :
    Within graph.step (w+1) (Edge.read (record w (bitQ b)++m) a) (.read m (b::a)) := by
  cases w with
  | zero => omega
  | succ k =>
    rw [record,List.append_assoc,List.singleton_append,digits]
    cases b <;> exact .cons rfl (skipT _ _ _ _ _ _)
theorem listT (h : 0 < w) (l a : Tape) :
    Within graph.step (l.length*(w+1)) (Edge.read (table w (l.map bitQ)) a)
      (.read [] (l.reverse++a)) := by
  induction l generalizing a with
  | nil => rw [List.length_nil,zero_mul];exact .exactT (.refl _)
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.map_cons,table_cons]
    exact (edgeT h x _ a).trans (ih _)
theorem flip (a b : Tape) :
    Within graph.step (a.length+1) (Edge.flip a b) (.done (a.reverse++b)) := by
  induction a generalizing b with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def graphCost (n w : ℕ) := n*n*(w+1)+(n*n+1+1)
theorem graphT (h : 0 < w) (g : Fin n → Fin n → Bool) :
    graph.Runs (graphCost n w) (mcode w (graphQ g)) (Key.Finish.graph g) := by
  let l := Key.Finish.graph g
  have e : l.map bitQ = Compact.matrix (graphQ g) := by
    simp [l,Key.Finish.graph,Edges.matrix,Edges.cells,Key.vs,List.map_flatMap,Compact.matrix,
      Addr.row,Function.comp_def,graphQ,bitQ]
  have len : l.length=n*n := by rw [←List.length_map (f:=bitQ),e,Compact.matrix_len]
  have u := listT h l []
  have v := flip l.reverse []
  rw [e,Compact.matrix_eq,len,List.append_nil] at u
  rw [List.length_reverse,len,List.reverse_reverse,List.append_nil] at v
  exact ⟨_,u.trans (.cons rfl v),rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
