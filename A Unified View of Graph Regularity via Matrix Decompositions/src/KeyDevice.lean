import KeyBatch
import KeyWrite
namespace GraphRegularity.Gate.Key
open Addr
inductive State where
  | next (a : Bank) (m : Store) (g raw ks kept : Rows)
  | read (a : Bank) (m : Store) (g raw ks kept : Rows)
  | eval (raw ks kept : Rows) (u : S)
  | div (a : Bank) (m : Store) (g raw ks kept : Rows) (u : Div)
  | seek (a : Bank) (m : Store) (g raw kept : Rows) (u : Search.State)
  | insert (a : Bank) (m : Store) (g raw kept : Rows) (skip : Bool) (u : Write.State)
  | putRow (a : Bank) (m : Store) (raw ks : Rows) (skip : Bool) (u : Write.State)
  | clean (a : Bank) (m : Store) (g ks kept : Rows)
  | done (a : Bank) (m : Store) (g kept : Rows)
def tick : State → Option State
  | .next a m g [] k t => some (.clean a m g k t)
  | .next a m g (v::l) k t => some (.read a m (none::g) (v::l) k t)
  | .read a m g (some v::l) k t => some (.read a m (some v::g) l k t)
  | .read a m g (none::l) k t => some (.eval l k t (.go [program] a ⟨m,g,[]⟩ []))
  | .eval l k t u =>
    match Addr.step u with
    | some v => some (.eval l k t v)
    | none => match u with
      | .go [] a e [] => some (.div a e.mem e.grid l k t (.next e.out []))
      | _ => none
  | .div a m g l k t u =>
    match step u with
    | some v => some (.div a m g l k t v)
    | none => match u with
      | .done x => some (.seek a m g l t (.next x k []))
      | _ => none
  | .seek a m g l t u =>
    match Search.step u with
    | some v => some (.seek a m g l t v)
    | none => match u with
      | .done x k z => some (.insert a m g l t z (.copy x k []))
      | _ => none
  | .insert a m g l t z u =>
    match Write.step z u with
    | some v => some (.insert a m g l t z v)
    | none => match u with
      | .done [] k => some (.putRow a m l k z (.take g t []))
      | _ => none
  | .putRow a m l k z u =>
    match Write.step z u with
    | some v => some (.putRow a m l k z v)
    | none => match u with
      | .done g t => some (.next a m g l k t)
      | _ => none
  | .clean a m g (_::k) t => some (.clean a m g k t)
  | .clean a m g [] t => some (.done a m g t)
  | _ => none
variable (a : Bank) (m : Store) (g l k t : Rows)
theorem readT' (x : Tape) :
    Trace tick (x.length+1) (.read a m g (Gate.row x ++ l) k t)
      (.eval l k t (.go [program] a ⟨m,x.reverse.map some ++ g,[]⟩ [])) := by
  induction x generalizing g with
  | nil => exact .cons rfl (.refl _)
  | cons v x ih =>
    simp only [List.reverse_cons,List.length_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem launch (x : Tape) :
    Trace tick (x.length+1+1) (.next a m g (Gate.row x.reverse ++ l) k t)
      (.eval l k t (.go [program] a ⟨m,Gate.row x ++ g,[]⟩ [])) := by
  have u := readT' a m (none::g) l k t x.reverse
  rw [List.length_reverse,List.reverse_reverse] at u
  have v : tick (.next a m g (Gate.row x.reverse ++ l) k t) =
      some (.read a m (none::g) (Gate.row x.reverse ++ l) k t) := by cases x.reverse <;> rfl
  rw [show Gate.row x ++ g = x.map some ++ none::g by simp [Gate.row]]
  exact .cons v u
theorem cleanT : Trace tick (k.length+1) (.clean a m g k t) (.done a m g t) := by
  induction k with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
end GraphRegularity.Gate.Key
