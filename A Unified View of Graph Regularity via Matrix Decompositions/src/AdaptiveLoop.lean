import AdaptiveClean
import AddrWeakEndpoint
namespace GraphRegularity.Gate.Blocks.Loop
open Machine Addr
inductive State (α : Type) where
  | setup (k : ℕ) (cur best : Rows) (old : Store) (s : Addr.State)
  | ready (k : ℕ) (first : Bool) (n : ℕ) (m : Store) (cur best : Rows) (old : Store)
  | copy (k : ℕ) (first : Bool) (n : ℕ) (cur best : Rows) (old : Store) (s : Copy.State Symbol)
  | packet (k : ℕ) (first : Bool) (m : Store) (best : Rows) (old : Store) (s : Strong.State α)
  | wipe (k : ℕ) (first : Bool) (n : ℕ) (m : Store) (cur best extra : Rows)
      (old score : Store) (s : Drain.State)
  | refine (k : ℕ) (first : Bool) (n : ℕ) (m : Store) (s : Change.State)
  | done (n : ℕ) (m : Store) (cur best : Rows) (score : Store)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .setup k p b d s =>
    match Addr.tick s with
    | some t => some (.setup k p b d t)
    | none => match s with
      | .done a [] m => some (.ready k true (a .size) m p b d)
      | _ => none
  | .ready 0 _ n m p b d => some (.done n m p b d)
  | .ready (k+1) f n m p b d => some (.copy k f n p b d (.flip m [] []))
  | .copy k f n p b d s =>
    match Copy.step s with
    | some t => some (.copy k f n p b d t)
    | none => match s with
      | .done m x => some (.packet k f m b d (Strong.start n x p))
      | _ => none
  | .packet k f m b d s =>
    match Strong.step o s with
    | some t => some (.packet k f m b d t)
    | none => match s with
      | .done g p a c r u v t => some (.wipe k f (a .size) m p b c d t (.wipe g r v (u .size)))
      | _ => none
  | .wipe k f n m p b c d t s =>
    match Drain.step s with
    | some y => some (.wipe k f n m p b c d t y)
    | none => some (.refine k f n m (Change.start p b c d t))
  | .refine k f n m s =>
    match Change.step f s with
    | some t => some (.refine k f n m t)
    | none => match s with
      | .done p b d => some (.ready k false n m p b d)
      | _ => none
  | .done .. => none
end GraphRegularity.Gate.Blocks.Loop
