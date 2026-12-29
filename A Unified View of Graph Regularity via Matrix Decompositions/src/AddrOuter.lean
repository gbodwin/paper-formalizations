import AddrWeak
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
inductive Outer (α : Type) where
  | setup (k : ℕ) (cur best : Grid) (old : Store) (u : State)
  | ready (k : ℕ) (f : Bool) (n : ℕ) (m : Store) (cur best : Grid) (old : Store)
  | clone (k : ℕ) (f : Bool) (n : ℕ) (m : Store) (best : Grid) (old : Store)
      (u : Copy.State (Option Bool))
  | duplicate (k : ℕ) (f : Bool) (n : ℕ) (cur best : Grid) (old : Store) (t : Grid)
      (u : Copy.State Symbol)
  | query (k : ℕ) (f : Bool) (m : Store) (cur best : Grid) (old : Store) (u : Q α)
  | decideBest (k : ℕ) (f : Bool) (n : ℕ) (m : Store) (u : Change.State)
  | done (n : ℕ) (m : Store) (cur best : Grid) (old : Store)

variable {α : Type} (o : Port α)
def advance : Outer α → Option (Outer α)
  | .setup k a b d u =>
    match tick u with
    | some v => some (.setup k a b d v)
    | none => match u with
      | .done r [] m => some (.ready k true (r .size) m a b d)
      | _ => none
  | .ready 0 _ n m a b d => some (.done n m a b d)
  | .ready (k+1) f n m a b d => some (.clone k f n m b d (.flip a [] []))
  | .clone k f n m b d u =>
    match Copy.step u with
    | some v => some (.clone k f n m b d v)
    | none => match u with
      | .done a t => some (.duplicate k f n a b d t (.flip m [] []))
      | _ => none
  | .duplicate k f n a b d t u =>
    match Copy.step u with
    | some v => some (.duplicate k f n a b d t v)
    | none => match u with
      | .done m x => some (.query k f m a b d (.work (initial n x t)))
      | _ => none
  | .query k f m a b d u =>
    match move o u with
    | some v => some (.query k f m a b d v)
    | none => match u with
      | .out r c s => some (.decideBest k f (r .size) m (Change.start a b c d s))
      | _ => none
  | .decideBest k f n m u =>
    match Change.step f u with
    | some v => some (.decideBest k f n m v)
    | none => match u with
      | .done a b d => some (.ready k false n m a b d)
      | _ => none
  | .done .. => none

def copyTime (n w : ℕ) := Copy.time (Change.size n) + (Copy.time (memSize n w)+1+1)+1
theorem copies (k n w : ℕ) (f : Bool) (m : Store) (a b : Grid) (d : Store)
    (hm : m.length = memSize n w) (ha : a.length ≤ Change.size n) :
    Within (advance o) (copyTime n w) (.ready (k+1) f n m a b d)
      (.query k f m a b d (.work (initial n m a))) := by
  have p := (Copy.clone a).lift (g := advance o) (.clone k f n m b d)
    (by intro x y h; simp only [advance,h])
  have q := (Copy.clone m).lift (g := advance o) (.duplicate k f n a b d a)
    (by intro x y h; simp only [advance,h])
  rw [hm] at q
  have t : Trace (advance o) (Copy.time a.length + (Copy.time (memSize n w)+1+1)+1)
      (.ready (k+1) f n m a b d) (.query k f m a b d (.work (initial n m a))) :=
    .cons rfl (p.trans (.cons rfl (q.trans (.cons rfl (.refl _)))))
  exact (Within.exactT t).mono (by unfold copyTime Copy.time; gcongr)
end GraphRegularity.Gate.Addr.Weak
