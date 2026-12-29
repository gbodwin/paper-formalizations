import RoundModel
namespace GraphRegularity.Gate.Pool
inductive State where
  | seed (n : ℕ) (s : Rows) (g : Tape)
  | again (s t : Rows) (g : Tape) (d : Store) (flags : Tape) (zero : Bool)
  | read (g : Tape) (d : Store) (flags : Tape) (zero : Option Bool) (r : ReadRow.State)
  | sum (s t : Rows) (d : Store) (flags : Tape) (zero : Bool) (r : Edges.State)
  | put (s t : Rows) (g flags : Tape) (zero : Bool) (r : Emit.State)
  | ready (t : Rows) (g : Tape) (d : Store) (flags : Tape) (zero : Bool)
deriving Repr
def step (m b : Bool) : State → Option State
  | .seed (n+1) s g => some (.seed n (some false::s) g)
  | .seed 0 s g => some (.read g [] [] none (ReadRow.start s []))
  | .again s t g d f z =>
      if s.isEmpty then some (.ready t g d f z)
      else some (.read g d f (some z) (ReadRow.start s t))
  | .read g d f z r =>
    match ReadRow.step r with
    | some u => some (.read g d f z u)
    | none => match r with
      | .done s t a c eligible =>
        let ok := if m then eligible else true
        some (.sum s t d (if z.isSome then ok::f else f) (z.getD ok) (.outer a c g [] 0))
      | _ => none
  | .sum s t d f z r =>
    match Edges.step r with
    | some u => some (.sum s t d f z u)
    | none => match r with
      | .done g x w => some (.put s t g f z (Emit.put w x b d))
      | _ => none
  | .put s t g f z r =>
    match Emit.step r with
    | some u => some (.put s t g f z u)
    | none => match r with
      | .done d => some (.again s t g d f z)
      | _ => none
  | .ready .. => none

def beginPool (n : ℕ) (s : Rows) (g : Tape) := State.seed n (none::s) g

theorem seedT (m b : Bool) (n : ℕ) (s : Rows) (g : Tape) :
    Trace (step m b) (n+1) (beginPool n s g)
      (.read g [] [] none (ReadRow.start (row (List.replicate n false) ++ s) [])) := by
  have aux (k : ℕ) (t : Rows) : Trace (step m b) (k+1) (.seed k t g)
      (.read g [] [] none (ReadRow.start (List.replicate k (some false) ++ t) [])) := by
    induction k generalizing t with
    | zero => exact .cons rfl (.refl _)
    | succ k ih =>
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
      exact .cons rfl (ih _)
  simpa [row,beginPool] using aux n (none::s)

def per (n : ℕ) := 2*n+2 + (Edges.time n + (width n*(width n+2)+1+(width n+1)+1)+1)+1

variable {V : Type} [DecidableEq V] [Fintype V]
variable (l : List V) (hn : l.Nodup) (hu : l.toFinset = Finset.univ)
variable (g : V → V → Bool) (m b : Bool)
include hn hu in
theorem single (S : Finset V) (s t : Rows) (d : Store) (f : Tape) (z : Option Bool) :
    let a := mask l S
    let graph := Edges.matrix g l l
    let ok := halves m l.length S.card
    Within (step m b) (per l.length)
      (.read graph d f z (ReadRow.start (row a.reverse ++ s) t))
      (.again s (row a ++ t) graph (record (width l.length) (points (graphQ g) b S) ++ d)
        (if z.isSome then ok::f else f) (z.getD ok)) := by
  intro a graph ok
  have h := (ReadRow.read s t a).lift (g := step m b) (.read graph d f z)
    (by intro x y e; simp only [step,e])
  have len : a.length = l.length := List.length_map _
  have card : a.count true = S.card := cardinal l hn hu S
  rw [len,card] at h
  let f' := if z.isSome then ok::f else f
  let z' := z.getD ok
  have u := (Edges.evaluate (mark S) g l).lift (g := step m b)
    (.sum s (row a ++ t) d f' z') (by intro x y e; simp only [step,e])
  have bound : Edges.total (mark S) g l l ≤ width l.length :=
    (Edges.totalBound _ _ _ _).trans (Nat.le_succ _)
  have v := (Emit.write (width l.length) _ b d bound).lift (g := step m b)
    (.put s (row a ++ t) graph f' z') (by intro x y e; simp only [step,e])
  rw [tallyPoints l hn hu] at v
  exact h.trans (.cons rfl ((Within.exactT u).trans (.cons rfl (v.trans (.one rfl)))))
end GraphRegularity.Gate.Pool
