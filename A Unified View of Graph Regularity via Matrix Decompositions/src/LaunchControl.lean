import LaunchHeader
namespace GraphRegularity.Gate.Launch
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {A : MatrixQ n} {C ε : ℚ}
inductive State (α : Type) where
  | setup (t : Store) (u : S)
  | score (t m : Store) (u : S)
  | erase (n : ℕ) (t m d h : Store)
  | masks (n k : ℕ) (t m d : Store) (a c : Rows)
  | run (u : GraphOut.State α)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .setup t u =>
    match Addr.step u with
    | some v => some (.setup t v)
    | none => match u with
      | .go [] r ⟨h,[],m⟩ [] => some (.score t m (.go [write 0] r ⟨h,[],[]⟩ []))
      | _ => none
  | .score t m u =>
    match Addr.step u with
    | some v => some (.score t m v)
    | none => match u with
      | .go [] r ⟨h,[],d⟩ [] => some (.erase (r .size) t m d h)
      | _ => none
  | .erase n t m d (_::h) => some (.erase n t m d h)
  | .erase n t m d [] => some (.masks n 0 t m d [none] [none])
  | .masks (n+1) k t m d a c => some (.masks n (k+1) t m d (some true::a) (some true::c))
  | .masks 0 k t m d a c => some (.run (GraphOut.launch α k a d m t c))
  | .run u => (GraphOut.step o u).map .run
theorem eraseT (n : ℕ) (t m d h : Store) :
    Within (step o) (h.length+1) (.erase n t m d h) (.masks n 0 t m d [none] [none]) := by
  induction h with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem masksT (n k : ℕ) (t m d : Store) (a c : Rows) :
    let p := List.replicate n (some true)
    Within (step o) (n+1) (.masks n k t m d a c)
      (.run (GraphOut.launch α (n+k) (p++a) d m t (p++c))) := by
  intro p
  induction n generalizing k a c with
  | zero => simp only [Nat.zero_add];exact .one rfl
  | succ n ih =>
    unfold p
    rw [Nat.succ_add n k,List.replicate_add,List.append_assoc,List.append_assoc]
    exact .cons rfl (ih _ _ _)
theorem encode [NeZero n] :
    Occ.Stack.encodePart (Occ.first (Fin n)) = List.replicate n (some true) ++ [none] := by
  simp [Occ.Stack.encodePart,Occ.Stack.code,Occ.first,Occ.Stack.tape,Occ.Stack.row,
    List.finRange_succ]
end GraphRegularity.Gate.Launch
