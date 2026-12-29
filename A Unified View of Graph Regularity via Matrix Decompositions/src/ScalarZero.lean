import ScalarQuotient
namespace GraphRegularity.Gate.Nonzero
inductive State where
  | check (s t : Tape) (seen : Bool)
  | back (s t : Tape) (seen : Bool)
  | done (s : Tape) (seen : Bool)
deriving Repr

def step : State → Option State
  | .check (i::s) t z => some (.check s (i::t) (z || i))
  | .check [] t z => some (.back t [] z)
  | .back (i::s) t z => some (.back s (i::t) z)
  | .back [] t z => some (.done t z)
  | _ => none
def start (s : Tape) := State.check s [] false
def time (w : ℕ) := w+1+(w+1)

theorem checkT (s t : Tape) (z : Bool) :
    Trace step (s.length+1) (.check s t z) (.back (s.reverse ++ t) [] (z || decide (0 < val s))) := by
  induction s generalizing t z with
  | nil => cases z <;> exact .cons rfl (.refl _)
  | cons i s ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    have e : (z || decide (0 < val (i::s))) = ((z || i) || decide (0 < val s)) := by
      cases z <;> cases i <;> simp [val]
    rw [e]
    exact .cons rfl (ih _ _)

theorem backT (s t : Tape) (z : Bool) :
    Trace step (s.length+1) (.back s t z) (.done (s.reverse ++ t) z) := by
  induction s generalizing t with
  | nil => exact .cons rfl (.refl _)
  | cons i s ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem test (s : Tape) :
    Trace step (time s.length) (start s) (.done s (decide (0 < val s))) := by
  have p := checkT s [] false
  have q := backT s.reverse [] (decide (0 < val s))
  rw [List.append_nil,Bool.false_or] at p
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at q
  exact p.trans q
end GraphRegularity.Gate.Nonzero
