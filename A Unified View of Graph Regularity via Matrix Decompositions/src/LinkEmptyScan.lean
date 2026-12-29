import LinkComplete
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Empty
inductive Scan where
  | read (x y : Store) (b : Bool)
  | flip (x y : Store) (b : Bool)
  | done (b : Bool) (x : Store)
def scan : Box Store (Bool × Store) where
  S := Scan
  start x := .read x [] false
  step
    | .read (.inr (b,c)::x) y a => some (.read x (.inr (b,c)::y) (a || b))
    | .read (.inl b::x) y a => some (.read x (.inl b::y) a)
    | .read [] y a => some (.flip y [] a)
    | .flip (x::s) y a => some (.flip s (x::y) a)
    | .flip [] y a => some (.done a y)
    | _ => none
  out
    | .done b x => some (b,x)
    | _ => none
def stream (x : Tape) := Compact.pack (x.map bitQ)
theorem compactOne (x : Tape) : stream x=table 1 (x.map bitQ) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [stream,List.map_cons,table_cons,Compact.pack,List.flatMap_cons,←ih]
    cases b <;> rfl
theorem readT (x : Tape) (y : Store) (a : Bool) :
    Within scan.step (2*x.length) (Scan.read (stream x) y a)
      (.read [] ((stream x).reverse++y) (a || x.any id)) := by
  induction x generalizing y a with
  | nil => cases a <;> exact .exactT (.refl _)
  | cons b x ih =>
    rw [List.length_cons,Nat.mul_succ,List.any_cons,←Bool.or_assoc]
    have e : stream (b::x)=.inr (b,true)::.inl false::stream x := by cases b <;> rfl
    rw [e,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
      List.singleton_append]
    exact .cons rfl (.cons rfl (ih _ _))
theorem flipT (x y : Store) (b : Bool) :
    Within scan.step (x.length+1) (Scan.flip x y b) (.done b (x.reverse++y)) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem scanT (x : Tape) :
    scan.Runs (Copy.time (2*x.length)) (stream x) (x.any id,stream x) := by
  have a := readT x [] false
  have z := flipT (stream x).reverse [] (x.any id)
  rw [List.append_nil,Bool.false_or] at a
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at z
  rw [show (stream x).length=2*x.length by rw [compactOne,table_length,List.length_map,Nat.mul_comm]] at z
  exact ⟨_,(a.trans (.one (by rfl : scan.step (Scan.read [] (stream x).reverse (x.any id)) =
    some (Scan.flip (stream x).reverse [] (x.any id))))).trans z,rfl,rfl⟩
end Empty
end GraphRegularity.Gate.Trial.Handoff
