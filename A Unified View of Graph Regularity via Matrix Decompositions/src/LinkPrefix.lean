import LinkEnum
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Exhaust
inductive P where
  | read (x y : Rows)
  | bits (x y : Rows)
  | flip (x y : Rows)
  | done (x : Rows)
def prepend (b : Bool) : Box Rows Rows where
  S := P
  start x := .read x []
  step
    | .read [] y => some (.flip y [])
    | .read (x::s) y => some (.bits (x::s) (some b::y))
    | .bits (some x::s) y => some (.bits s (some x::y))
    | .bits (none::s) y => some (.read s (none::y))
    | .flip (x::s) y => some (.flip s (x::y))
    | .flip [] y => some (.done y)
    | _ => none
  out
    | .done x => some x
    | _ => none
variable (b : Bool)
theorem bitsT (x : Tape) (s t : Rows) :
    Within (prepend b).step (Gate.row x).length (P.bits (Gate.row x++s) t)
      (.read s ((Gate.row x).reverse++t)) := by
  induction x generalizing t with
  | nil => exact .one rfl
  | cons a x ih =>
    rw [show Gate.row (a::x)=some a::Gate.row x from rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact .cons rfl (ih _)
theorem rowsT (ts : List Tape) (t : Rows) :
    Within (prepend b).step (grow b ts).length (P.read (emit ts) t)
      (.read [] ((grow b ts).reverse++t)) := by
  induction ts generalizing t with
  | nil => exact .exactT (.refl _)
  | cons a ts ih =>
    rw [show grow b (a::ts)=(some b::Gate.row a)++grow b ts from rfl,List.reverse_append,
      List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
      List.length_append,List.length_cons,Nat.succ_add]
    have step : (prepend b).step (P.read (emit (a::ts)) t)=some (P.bits (Gate.row a++emit ts) (some b::t)) := by
      cases a <;> rfl
    exact .cons step ((bitsT b a _ _).trans (ih _))
theorem flipRows (x y : Rows) :
    Within (prepend b).step (x.length+1) (P.flip x y) (.done (x.reverse++y)) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem prependT (ts : List Tape) :
    (prepend b).Runs (Copy.time (grow b ts).length) (emit ts) (grow b ts) := by
  have u := rowsT b ts []
  have v := flipRows b (grow b ts).reverse []
  rw [List.append_nil] at u
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at v
  exact ⟨_,(u.trans (.one (by rfl : (prepend b).step (P.read [] (grow b ts).reverse) =
    some (P.flip (grow b ts).reverse [])))).trans v,rfl,rfl⟩
end Exhaust
end GraphRegularity.Gate.Trial.Handoff
