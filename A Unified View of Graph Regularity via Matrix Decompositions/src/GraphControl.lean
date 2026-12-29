import GraphGrid
namespace GraphRegularity.Gate.GraphOut
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {e : Env} {d : Data n} {P : Occ.Part (Fin n)}
open Occ.Stack (encodePart)
structure Scratch where
  k : ℕ
  t : Store
  a : Rows
  b : Rows
  score : Store
inductive State (α : Type) where
  | run (s : Calib.Route.State α)
  | clone (n : ℕ) (m : Store) (z : Scratch) (u : Copy.State (Option Bool))
  | grid (z : Scratch) (p : Rows) (u : Addr.State)
  | diag (m : Store) (z : Scratch) (u : Select.Diagonal.State)
  | work (forward : Bool) (p : Rows) (z : Scratch) (u : S)
  | done (n : ℕ) (forward : Bool) (p : Rows) (out : Store) (z : Scratch) (m : Store) (g : Rows)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .run s =>
    match Calib.Route.step o s with
    | some v => some (.run v)
    | none => match s with
      | .active t (.done n m a b d) => some (.clone n m ⟨0,t,a,[],d⟩ (.flip b [] []))
      | .trivial n k t m a b d => some (.work false a ⟨k,t,[],b,d⟩ (start n .empty m []))
      | .singletons n t m a b d => some (.diag m ⟨0,t,a,b,d⟩ (.row n 0 0 []))
      | _ => none
  | .clone n m z u =>
    match Copy.step u with
    | some v => some (.clone n m z v)
    | none => match u with
      | .done p q => some (.grid z p (initial n m q))
      | _ => none
  | .grid z p u =>
    match Grid.advanceG u with
    | some v => some (.grid z p v)
    | none => match u with
      | .exec s => some (.work false p z s)
      | _ => none
  | .diag m z u =>
    match Select.Diagonal.step u with
    | some v => some (.diag m z v)
    | none => match u with
      | .done n k p => some (.work true p {z with k:=k} (start n .single m []))
      | _ => none
  | .work f p z u =>
    match Addr.step u with
    | some v => some (.work f p z v)
    | none => match u with
      | .go [] r e [] => some (.done (r .size) f p e.out z e.mem e.grid)
      | _ => none
  | _ => none
def labels (f : Bool) (P : Occ.Part (Fin n)) :=
  if f then Occ.Stack.tape (Occ.Stack.code P) else encodePart P
def tables (w : ℕ) (Y : Occ.Result (Fin n)) := vcode w Y.node ++ mcode w Y.edge
def saved (k : ℕ) (s : State α) (w : ℕ) (Y : Occ.Result (Fin n)) :=
  ∃ f z m g, Within (step o) k s (.done n f (labels f Y.partition) (tables w Y) z m g)
theorem disc (n : ℕ) : labels true (Occ.discrete (Equiv.refl (Fin n))) = Pack.grid n := by
  simp [labels,Pack.grid,eqGrid,Occ.Stack.inputRows,Occ.Stack.code,Occ.discrete,eq_comm]
  rfl
def time (n w : ℕ) :=
  (n*(n+2)+1+1)+(Copy.time (n*(n+1))+1+(gridTime n+1)+(duration n w+1))+1
theorem finalT (z : Mode) (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (P : Occ.Part (Fin n)) (f : Bool) (p : Rows) (u : Scratch) :
    let w := resWidth n b
    let m := memory w d
    let g := inputGrid z P
    Within (step o) (duration n w+1) (.work f p u (start n z m g))
      (.done n f p (output w z d P) u m g) := by
  intro w m g
  have t := (write z ha hd P).lift (g:=step o) (.work f p u)
    (by intro i j e;simp only [step,e])
  exact t.trans (.one rfl)
end GraphRegularity.Gate.GraphOut
