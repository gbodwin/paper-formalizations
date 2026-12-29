import KeyExchange
import KeySchedule
namespace GraphRegularity.Gate.Blocks.Stream
open Machine Addr
structure Core where
  a : Bank
  m : Store
  g : Rows
inductive State (α : Type) where
  | list (a : Bank) (m : Store) (s : Blocks.State)
  | next (p : Rows) (e : Core) (c : Rows) (t : Store)
  | call (p c : Rows) (t : Store) (s : Ask.State α)
  | save (p : Rows) (e : Core) (last : Bool) (x c : Rows) (y t : Store)
  | done (p : Rows) (e : Core) (c : Rows) (t : Store)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .list a m s =>
    match Blocks.step s with
    | some u => some (.list a m u)
    | none => match s with
      | .done p g => some (.next p ⟨a,m,g⟩ [] [])
      | _ => none
  | .next p ⟨a,m,[]⟩ c t => some (.save p ⟨a,m,[]⟩ true c [] t [])
  | .next p e c t => some (.call p c t (Ask.start e.a e.m e.g))
  | .call p c t s =>
    match Ask.step o s with
    | some u => some (.call p c t u)
    | none => match s with
      | .solve g m (.out a x y) => some (.save p ⟨a,m,g⟩ false x c y t)
      | _ => none
  | .save p e z (i::x) c y t => some (.save p e z x (i::c) y t)
  | .save p e z [] c (i::y) t => some (.save p e z [] c y (i::t))
  | .save p e false [] c [] t => some (.next p e c t)
  | .save p e true [] c [] t => some (.done p e c t)
  | _ => none

variable (p : Rows) (e : Core) (z : Bool) (x c : Rows) (y t : Store)
theorem masks :
    Trace (step o) x.length (.save p e z x c y t)
      (.save p e z [] (x.reverse ++ c) y t) := by
  induction x generalizing c with
  | nil => exact .refl _
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem scores :
    Trace (step o) y.length (.save p e z [] c y t)
      (.save p e z [] c [] (y.reverse ++ t)) := by
  induction y generalizing t with
  | nil => exact .refl _
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem move :
    Trace (step o) (x.length+y.length+1) (.save p e z x c y t)
      (if z then .done p e (x.reverse ++ c) (y.reverse ++ t)
        else .next p e (x.reverse ++ c) (y.reverse ++ t)) := by
  exact ((masks o p e z x c y t).trans (scores o p e z _ y t)).trans
    (.cons (by cases z <;> rfl) (.refl _))
end GraphRegularity.Gate.Blocks.Stream
