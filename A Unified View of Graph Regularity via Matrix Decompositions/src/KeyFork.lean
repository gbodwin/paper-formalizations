import KeyCompress
namespace GraphRegularity.Gate.Key.Fork
open Machine TableRun
inductive State where
  | unite (a : Addr.Bank) (m : Store) (g l r : Rows) (x : Tape)
  | maskBack (a : Addr.Bank) (m : Store) (g l r : Rows) (x : Tape)
  | join (a : Addr.Bank) (m : Store) (g : Rows) (s : Join.State)
  | drain (a : Addr.Bank) (m : Store) (g r raw : Rows)
  | sort (s : Key.State)
  | label (a : Addr.Bank) (m : Store) (s : Write.State)
  | done (a : Addr.Bank) (m : Store) (g out : Rows)
def step : State → Option State
  | .unite a m g (some i::l) (some j::r) x =>
    some (.unite a m g l r ((i || j)::x))
  | .unite a m g (none::l) (none::r) x => some (.maskBack a m (none::g) l r x)
  | .maskBack a m g l r (i::x) => some (.maskBack a m (some i::g) l r x)
  | .maskBack a m g l r [] => some (.join a m g (.next l r []))
  | .join a m g s =>
    match Join.step s with
    | some u => some (.join a m g u)
    | none => match s with
      | .done r raw => some (.drain a m g r raw)
      | _ => none
  | .drain a m g (_::r) raw => some (.drain a m g r raw)
  | .drain a m g [] raw => some (.sort (.next a m g raw [] []))
  | .sort s =>
    match Key.tick s with
    | some u => some (.sort u)
    | none => match s with
      | .done a m g t => some (.label a m (.take g t []))
      | _ => none
  | .label a m s =>
    match Write.step false s with
    | some u => some (.label a m u)
    | none => match s with
      | .done g t => some (.done a m g t)
      | _ => none
  | _ => none
variable (a : Addr.Bank) (m : Store) (g l r : Rows)
theorem backT (x : Tape) :
    Trace step (x.length+1) (.maskBack a m g l r x)
      (.join a m (x.reverse.map some ++ g) (.next l r [])) := by
  induction x generalizing g with
  | nil => exact .cons rfl (.refl _)
  | cons i x ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem uniteT {V : Type} [DecidableEq V] (X Y : Finset V) (v : List V) (t : Tape) :
    Trace step (v.length+1)
      (.unite a m g (row (mask v X) ++ l) (row (mask v Y) ++ r) t)
      (.maskBack a m (none::g) l r ((mask v (X ∪ Y)).reverse ++ t)) := by
  induction v generalizing t with
  | nil => exact .cons rfl (.refl _)
  | cons i v ih =>
    have eq : mark (X ∪ Y) i = (mark X i || mark Y i) := by simp [mark]
    simp only [List.length_cons,mask,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,eq]
    exact .cons rfl (ih _)
theorem drainT (raw : Rows) :
    Trace step (r.length+1) (.drain a m g r raw) (.sort (.next a m g raw [] [])) := by
  induction r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

variable {n : ℕ} (X Y : Finset (Fin n))
theorem prepare :
    Trace step (n+1+(n+1))
      (.unite a m g (encode (mark X) ++ l) (encode (mark Y) ++ r) [])
      (.join a m (encode (mark (X ∪ Y)) ++ g) (.next l r [])) := by
  have t := uniteT a m g l r X Y (vs n) []
  rw [List.append_nil,show (vs n).length = n by simp [vs]] at t
  have u := backT a m (none::g) l r (mask (vs n) (X ∪ Y)).reverse
  rw [List.reverse_reverse,List.length_reverse,show (mask (vs n) (X ∪ Y)).length = n by simp [mask,vs]] at u
  rw [show encode (mark (X ∪ Y)) ++ g = (mask (vs n) (X ∪ Y)).map some ++ none::g by
    simp [encode,mask,row]]
  exact t.trans u
end GraphRegularity.Gate.Key.Fork
