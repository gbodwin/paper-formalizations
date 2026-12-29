import RoundSixteen
namespace GraphRegularity.Gate.Join
inductive State where
  | next (l r d : Rows)
  | take (l r d : Rows) (a : Tape)
  | flip (l r b d : Rows) (a x : Tape)
  | outer (l r b d : Rows) (x : Tape)
  | inner (l r b d : Rows) (x a : Tape)
  | drop (l b d : Rows) (x : Tape)
  | back (l r b d : Rows)
  | done (r d : Rows)
deriving Repr

def step : State → Option State
  | .next [] r d => some (.done r d)
  | .next (v::l) r d => some (.take (v::l) r d [])
  | .take (some v::l) r d a => some (.take l r d (v::a))
  | .take (none::l) r d a => some (.flip l r [] d a [])
  | .flip l r b d (v::a) x => some (.flip l r b d a (v::x))
  | .flip l r b d [] x => some (.outer l r b d x)
  | .outer l [] b d x => some (.drop l b d x)
  | .outer l (v::r) b d x => some (.inner l (v::r) b (none::d) x [])
  | .inner l (some y::r) b d (v::x) a =>
    some (.inner l r (some y::b) (some (v || y)::d) x (v::a))
  | .inner l (none::r) b d [] a => some (.flip l r (none::b) d a [])
  | .drop l b d (_::x) => some (.drop l b d x)
  | .drop l b d [] => some (.back l [] b d)
  | .back l r (v::b) d => some (.back l (v::r) b d)
  | .back l r [] d => some (.next l r d)
  | _ => none

variable (l r b d : Rows)
theorem takeT (a x : Tape) :
    Trace step (x.length+1) (.take (row x ++ l) r d a)
      (.flip l r [] d (x.reverse ++ a) []) := by
  induction x generalizing a with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem flipT (a x : Tape) :
    Trace step (a.length+1) (.flip l r b d a x) (.outer l r b d (a.reverse ++ x)) := by
  induction a generalizing x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem dropT (x : Tape) :
    Trace step (x.length+1) (.drop l b d x) (.back l [] b d) := by
  induction x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem backT :
    Trace step (b.length+1) (.back l r b d) (.next l (b.reverse ++ r) d) := by
  induction b generalizing r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

variable {V : Type} [DecidableEq V] (X Y : Finset V) (vs : List V)
theorem innerT (a : Tape) :
    Trace step (vs.length+1)
      (.inner l (row (mask vs Y) ++ r) b d (mask vs X) a)
      (.flip l r ((row (mask vs Y)).reverse ++ b)
        (((mask vs (X ∪ Y)).reverse.map some) ++ d) ((mask vs X).reverse ++ a) []) := by
  induction vs generalizing b d a with
  | nil => exact .cons rfl (.refl _)
  | cons i vs ih =>
    have eq : mark (X ∪ Y) i = (mark X i || mark Y i) := by simp [mark]
    simp only [List.length_cons,mask,List.map_cons,List.reverse_cons,List.map_append,
      List.append_assoc,row,List.cons_append,eq,List.nil_append,List.map_nil] at ih ⊢
    exact .cons rfl (ih _ _ _)
theorem openRow (a : Tape) :
    step (.outer l (row a ++ r) b d (mask vs X)) =
      some (.inner l (row a ++ r) b (none::d) (mask vs X) []) := by cases a <;> rfl
theorem openLeft (a : Tape) :
    step (.next (row a ++ l) r d) = some (.take (row a ++ l) r d []) := by cases a <;> rfl
end GraphRegularity.Gate.Join
