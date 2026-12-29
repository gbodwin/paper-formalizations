import GateCompare
namespace GraphRegularity.Gate

/-- All natural fields are unary stacks. A fork consumes one stack and
pushes two empty stacks in lockstep. Each transition examines at most
one symbol on each stack that it touches. -/
inductive Scan where
  | load (d : Store) (t u : Tape) (i j : ℕ) (seed : Bool)
  | next (d : Store) (u : Tape) (i j : ℕ) (eligible : Bool)
  | forkL (d : Store) (u : Tape) (k i a j : ℕ) (x y : Bool)
  | forkR (d : Store) (u : Tape) (k i a j b : ℕ) (x y : Bool)
  | run (u : Tape) (i j : ℕ) (x y : Bool) (s : Device)
  | dropOld (d : Store) (u : Tape) (i j : ℕ) (x : Bool)
  | replace (d : Store) (u : Tape) (k i j : ℕ) (x : Bool)
  | out (d : Store) (j : ℕ) (y : Bool)
deriving Repr

def keep (x y c : Bool) := !x || (y && c)
def tick : Scan → Option Scan
  | .load d (x::t) u i j s => some (.load d t (x::u) (i+1) (j+1) s)
  | .load d [] u i j s => some (.next d u i j s)
  | .next d (x::u) (i+1) j y => some (.forkL d u i 0 0 j x y)
  | .next d [] 0 j y => some (.out d j y)
  | .forkL d u (k+1) i a j x y => some (.forkL d u k (i+1) (a+1) j x y)
  | .forkL d u 0 i a j x y => some (.forkR d u j i a 0 0 x y)
  | .forkR d u (k+1) i a j b x y => some (.forkR d u k i a (j+1) (b+1) x y)
  | .forkR d u 0 i a j b x y => some (.run u i j x y (start d a b))
  | .run u i j x y s =>
    match step s with
    | some s' => some (.run u i j x y s')
    | none => match s with
      | .done d c =>
          some (if keep x y c then .next d u i j y else .dropOld d u i j x)
      | _ => none
  | .dropOld d u i (j+1) x => some (.dropOld d u i j x)
  | .dropOld d u i 0 x => some (.replace d u i 0 0 x)
  | .replace d u (k+1) i j x => some (.replace d u k (i+1) (j+1) x)
  | .replace d u 0 i j x => some (.next d u i j x)
  | _ => none

variable (d : Store) (u : Tape) (i j k a b : ℕ) (x y : Bool)
theorem loadT (t : Tape) :
    Trace tick (t.length+1) (.load d t u i j y)
      (.next d (t.reverse ++ u) (i+t.length) (j+t.length) y) := by
  induction t generalizing u i j with
  | nil => exact .cons rfl (.refl _)
  | cons z t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [← add_assoc i,add_right_comm i,← add_assoc j,add_right_comm j]
    exact .cons rfl (ih _ _ _)

theorem leftT : Trace tick (k+1) (.forkL d u k i a j x y)
    (.forkR d u j (i+k) (a+k) 0 0 x y) := by
  induction k generalizing i a with
  | zero => exact .cons rfl (.refl _)
  | succ k ih =>
    rw [← add_assoc i,add_right_comm i,← add_assoc a,add_right_comm a]
    exact .cons rfl (ih _ _)

theorem rightT : Trace tick (k+1) (.forkR d u k i a j b x y)
    (.run u i (j+k) x y (start d a (b+k))) := by
  induction k generalizing j b with
  | zero => exact .cons rfl (.refl _)
  | succ k ih =>
    rw [← add_assoc j,add_right_comm j,← add_assoc b,add_right_comm b]
    exact .cons rfl (ih _ _)

theorem replaceT : Trace tick (k+1) (.replace d u k i j x)
    (.next d u (i+k) (j+k) x) := by
  induction k generalizing i j with
  | zero => exact .cons rfl (.refl _)
  | succ k ih =>
    rw [← add_assoc i,add_right_comm i,← add_assoc j,add_right_comm j]
    exact .cons rfl (ih _ _)

theorem dropT : Trace tick (j+1) (.dropOld d u i j x) (.replace d u i 0 0 x) := by
  induction j with
  | zero => exact .cons rfl (.refl _)
  | succ j ih => exact .cons rfl ih
end GraphRegularity.Gate
