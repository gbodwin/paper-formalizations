import SelectGrid
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
abbrev Work := Batch.Layer (Batch.Layer (Batch.Layer (Batch.Layer Batch.Job)))
inductive State where
  | count (s : Count)
  | grid (k : ℕ) (m : Store) (s : Diagonal.State)
  | run (s : Batch.Task Work)
  | drop (n k t c : ℕ) (m : Store) (g y r : Rows)
  | rank (c : ℕ) (s : Rank.State)
  | done (n c : ℕ) (m : Store) (answer : Option (Rows × Store))
def step (F : Pack.Port) : State → Option State
  | .count s =>
    match count s with
    | some v => some (.count v)
    | none => match s with
      | .done n m 0 => some (.done n 0 m none)
      | .done n m (k+1) => some (.grid (k+1) m (.row n 0 0 []))
      | _ => none
  | .grid k m s =>
    match Diagonal.step s with
    | some v => some (.grid k m v)
    | none => match s with
      | .done n t g => some (.run (.run ((Batch.driver F).start ⟨n,k,t,m,g,[],[],0⟩)))
      | _ => none
  | .run s =>
    match Batch.next (Batch.driver F) s with
    | some v => some (.run v)
    | none => match s with
      | .done ⟨n,k,t,m,g,[],y,c⟩ => some (.drop n k t c m g y [])
      | _ => none
  | .drop n (k+1) t c m g y r => some (.drop n k t c m g y r)
  | .drop n 0 (t+1) c m g y r => some (.drop n 0 t c m g y r)
  | .drop n 0 0 c m (_::g) y r => some (.drop n 0 0 c m g y r)
  | .drop n 0 0 c m [] (v::y) r => some (.drop n 0 0 c m [] y (v::r))
  | .drop n 0 0 c m [] [] r => some (.rank c (Rank.start n m r))
  | .rank c s =>
    match Rank.step s with
    | some v => some (.rank c v)
    | none => match s with
      | .done n m r x => some (.done n c m (some (r,x)))
      | _ => none
  | _ => none
theorem dropT (F : Pack.Port) (n k t c : ℕ) (m : Store) (g y r : Rows) :
    Within (step F) (k+(t+(g.length+(y.length+1)))) (.drop n k t c m g y r)
      (.rank c (Rank.start n m (y.reverse++r))) := by
  induction k with
  | succ _ ih => rw [Nat.succ_add]; exact .cons rfl ih
  | zero =>
    rw [zero_add]
    induction t with
    | succ _ ih => rw [Nat.succ_add]; exact .cons rfl ih
    | zero =>
      rw [zero_add]
      induction g with
      | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
      | nil =>
        rw [List.length_nil,zero_add]
        induction y generalizing r with
        | nil => exact .one rfl
        | cons _ _ ih =>
          rw [List.reverse_cons,List.append_assoc,List.singleton_append]
          exact .cons rfl (ih _)
theorem gridLen (n : ℕ) : (Pack.grid n).length = n*(n+1) := by
  have u (l : List (Fin n)) : (l.flatMap Diagonal.line).length = l.length*(n+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,add_comm]
      simp [Diagonal.line,Occ.Stack.row]
  have eq : Pack.grid n = (List.finRange n).flatMap Diagonal.line := by
    simp [Pack.grid,eqGrid,Occ.Stack.tape,Occ.Stack.inputRows,List.flatMap_map]
    rfl
  rw [eq,u,List.length_finRange]
end GraphRegularity.Gate.Select
