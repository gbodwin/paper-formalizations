import RoundTrace
namespace GraphRegularity.Gate.Copy
/-- Used only at fixed finite alphabets. No unbounded stack is shared. -/
inductive State (α : Type) where
  | flip (a b t : List α)
  | push (p a b : List α)
  | done (a b : List α)
deriving Repr

variable {α : Type}
def step : State α → Option (State α)
  | .flip (x::a) b t => some (.flip a (x::b) t)
  | .flip [] b t => some (.push b [] t)
  | .push (x::p) a b => some (.push p (x::a) (x::b))
  | .push [] a b => some (.done a b)
  | _ => none

theorem flipT (a b t : List α) :
    Trace step (a.length+1) (.flip a b t) (.push (a.reverse ++ b) [] t) := by
  induction a generalizing b with
  | nil => exact .cons rfl (.refl _)
  | cons x a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem pushT (p a b : List α) :
    Trace step (p.length+1) (.push p a b) (.done (p.reverse ++ a) (p.reverse ++ b)) := by
  induction p generalizing a b with
  | nil => exact .cons rfl (.refl _)
  | cons x p ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _)
def time (n : ℕ) := n+1+(n+1)
theorem both (s t : List α) :
    Trace step (time s.length) (.flip s [] t) (.done s (s ++ t)) := by
  have a := flipT s [] t
  have b := pushT s.reverse [] t
  rw [List.append_nil] at a
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  exact a.trans b
theorem clone (s : List α) :
    Trace step (time s.length) (.flip s [] []) (.done s s) := by
  simpa using both s []
end GraphRegularity.Gate.Copy
