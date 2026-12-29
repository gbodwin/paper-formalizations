import OrbitRead
namespace GraphRegularity.Gate.Round
open Machine
inductive State where
  | next (s t : Store)
  | scan (s t a : Store)
  | zero (s t a : Store) (q : Tape)
  | restore (s t a b : Store)
  | run (s t : Store) (d : Key.Div)
  | flip (s t : Store) (q r : Tape)
  | emit (s t : Store) (q : Tape) (u : Bool)
  | back (t y : Store)
  | done (y : Store)
def step : State → Option State
  | .next [] t => some (.back t [])
  | .next (x::s) t => some (.scan (x::s) t [])
  | .scan (.inr x::s) t a => some (.scan s t (.inr x::a))
  | .scan (.inl true::s) t a => some (.zero s t a [])
  | .scan (.inl false::s) t a => some (.restore s t a [.inl false])
  | .zero s t (_::a) q => some (.zero s t a (false::q))
  | .zero s t [] q => some (.emit s t q true)
  | .restore s t (x::a) b => some (.restore s t a (x::b))
  | .restore s t [] b => some (.run s t (.next b []))
  | .run s t d =>
    match Key.step d with
    | some c => some (.run s t c)
    | none => match d with
      | .done q => some (.flip s t q [])
      | _ => none
  | .flip s t (x::q) r => some (.flip s t q (x::r))
  | .flip s t [] r => some (.emit s t r true)
  | .emit s t (x::q) u => some (.emit s (.inr (x,u)::t) q false)
  | .emit s t [] _ => some (.next s (.inl false::t))
  | .back (x::t) y => some (.back t (x::y))
  | .back [] y => some (.done y)
  | _ => none
variable (s t a : Store)
def branch (s t a : Store) (z : Bool) : State :=
  if z then .zero s t a [] else .restore s t a [.inl false]
theorem scanT (w x y : ℕ) (z : Bool) :
    Within step (w+1) (.scan (digits w x y ++ .inl z::s) t a)
      (branch s t ((digits w x y).reverse ++ a) z) := by
  induction w generalizing x y a with
  | zero => cases z <;> exact .one rfl
  | succ w ih =>
    rw [digits,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _ _)
theorem zeroT (q : Tape) :
    Within step (a.length+1) (.zero s t a q) (.emit s t (bits a.length 0 ++ q) true) := by
  induction a generalizing q with
  | nil => exact .one rfl
  | cons _ a ih =>
    have e (k : ℕ) : bits k 0 = List.replicate k false := by
      induction k with
      | zero => rfl
      | succ k h => rw [bits,List.replicate_succ];simp [h]
    rw [List.length_cons,e,List.replicate_add,List.append_assoc,← e]
    exact .cons rfl (ih _)
theorem restoreT (b : Store) :
    Within step (a.length+1) (.restore s t a b) (.run s t (.next (a.reverse ++ b) [])) := by
  induction a generalizing b with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem flipT (q r : Tape) :
    Within step (q.length+1) (.flip s t q r) (.emit s t (q.reverse ++ r) true) := by
  induction q generalizing r with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem emitT (w x : ℕ) (u : Bool) :
    Within step (w+1) (.emit s t (bits w x) u)
      (.next s (.inl false::((digits w x u.toNat).reverse ++ t))) := by
  induction w generalizing x t u with
  | zero => exact .one rfl
  | succ w ih =>
    rw [digits,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases u <;> exact .cons rfl (ih _ _ false)
theorem backT (y : Store) :
    Within step (t.length+1) (.back t y) (.done (t.reverse ++ y)) := by
  induction t generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
end GraphRegularity.Gate.Round
