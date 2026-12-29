import AxisTest
import AxisRows
namespace GraphRegularity.Gate.Axis.Scan
open Machine Addr
abbrev Queue := Axis.Rows.Tape
inductive State where
  | next (e : Base) (x : Store) (l a : Queue)
  | read (e : Base) (x : Store) (a : Queue) (s : Rows.State)
  | probe (l a : Queue) (s : Test.State)
  | act (l a : Queue) (s : Work.State)
  | discard (e : Base) (x : Store) (l a : Queue) (y v : Store)
  | push (e : Base) (x : Store) (l : Queue) (s : Rows.State)
  | release (e : Base) (x : Store) (a : Queue)
  | restore (e : Base) (s : Rows.State)
  | wipe (e : Base) (x y v : Store) (l a : Queue)
  | hit (e : Base) (v : Store)
  | again (e : Base) (l : Queue)
def step (z : Bool) : State → Option State
  | .next e x [] a => some (.release e x a)
  | .next e x l a => some (.read e x a (.take l []))
  | .read e x a s =>
    match Rows.step s with
    | some t => some (.read e x a t)
    | none => match s with
      | .out l y => some (if z then .probe l a (Test.start e x y) else .act l a (Work.begin e x y))
      | _ => none
  | .probe l a s =>
    match Test.step true s with
    | some t => some (.probe l a t)
    | none => match s with
      | .done e x y _ nz => some (if nz then .act l a (Work.begin e x y)
                                 else .push e x l (.push y a))
      | _ => none
  | .act l a s =>
    match Work.step (.act z) s with
    | some t => some (.act l a t)
    | none => match s with
      | .done e x y v => some (if z then .wipe e x y v l a else .discard e x l a y v)
      | _ => none
  | .discard e x l a (_::y) v => some (.discard e x l a y v)
  | .discard e x l a [] v => some (.push e x l (.push v a))
  | .push e x l s =>
    match Rows.step s with
    | some t => some (.push e x l t)
    | none => match s with
      | .done a => some (.next e x l a)
      | _ => none
  | .release e (_::x) a => some (.release e x a)
  | .release e [] a => some (.restore e (.restore a []))
  | .restore e s =>
    match Rows.step s with
    | some t => some (.restore e t)
    | none => match s with
      | .done l => some (.again e l)
      | _ => none
  | .wipe e (_::x) y v l a => some (.wipe e x y v l a)
  | .wipe e [] (_::y) v l a => some (.wipe e [] y v l a)
  | .wipe e [] [] v (_::l) a => some (.wipe e [] [] v l a)
  | .wipe e [] [] v [] (_::a) => some (.wipe e [] [] v [] a)
  | .wipe e [] [] v [] [] => some (.hit e v)
  | _ => none
variable (z : Bool) (e : Base) (x y v : Store) (l a : Queue)
theorem discardT :
    Trace (step z) (y.length+1) (.discard e x l a y v) (.push e x l (.push v a)) := by
  induction y with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem releaseT :
    Trace (step z) (x.length+1) (.release e x a) (.restore e (.restore a [])) := by
  induction x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem wipeT :
    Trace (step z) (x.length+(y.length+(l.length+(a.length+1))))
      (.wipe e x y v l a) (.hit e v) := by
  induction x with
  | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
  | nil =>
    rw [List.length_nil,zero_add]
    induction y with
    | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
    | nil =>
      rw [List.length_nil,zero_add]
      induction l with
      | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
      | nil =>
        rw [List.length_nil,zero_add]
        induction a with
        | nil => exact .cons rfl (.refl _)
        | cons _ _ ih => exact .cons rfl ih
end GraphRegularity.Gate.Axis.Scan
