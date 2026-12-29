import KeyNode
namespace GraphRegularity.Gate.Key.Pile
abbrev Stack := List (Option (Option Bool))
def pack (x : Rows) (s : Stack) := x.reverse.map some ++ none::s
inductive Move where
  | push (l : Rows) (s : Stack)
  | pop (s : Stack) (l : Rows)
  | up (s : Stack)
  | down (s : Stack) (l : Rows)
def step : Move → Option Move
  | .push (x::l) s => some (.push l (some x::s))
  | .push [] s => some (.up s)
  | .pop (some x::s) l => some (.pop s (x::l))
  | .pop (none::s) l => some (.down s l)
  | _ => none

theorem putT (l : Rows) (s : Stack) :
    Trace step (l.length+1) (.push l s) (.up (l.reverse.map some ++ s)) := by
  induction l generalizing s with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem popT (l : Rows) (s : Stack) (d : Rows) :
    Trace step (l.length+1) (.pop (l.map some ++ none::s) d) (.down s (l.reverse ++ d)) := by
  induction l generalizing d with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _)
theorem takeT (l : Rows) (s : Stack) :
    Trace step (l.length+1) (.pop (pack l s) []) (.down s l) := by
  simpa only [pack,List.reverse_reverse,List.length_reverse,List.append_nil] using popT l.reverse s []
end GraphRegularity.Gate.Key.Pile
