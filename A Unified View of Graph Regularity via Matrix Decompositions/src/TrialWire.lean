import TrialFlow
namespace GraphRegularity.Gate.Trial
open Machine Addr
namespace Box
theorem wiring {A B C D Z : Type} {k : ℕ} (P : Box A B) (f : C → A × Z) (g : B → Z → D)
    {x : C} {y : D} {a : A} {b : B} (z : Z)
    (p : P.Runs k a b) (h : f x = (a,z)) (u : g b z = y) :
    (P.route f g).Runs k x y := u ▸ p.routeT x z h
end Box

variable {α : Type}
def wipe (α : Type) : Box (List α) Unit where
  S := List α
  start := id
  step
    | [] => none
    | _::t => some t
  out
    | [] => some ()
    | _ => none
theorem wipeT (l : List α) : (wipe α).Runs l.length l () := by
  suffices v : Within (wipe α).step l.length l [] from ⟨_,v,rfl,rfl⟩
  induction l with
  | nil => exact .exactT (.refl _)
  | cons _ _ ih => exact .cons rfl ih

def copy (α : Type) : Box (List α × List α) (List α × List α) where
  S := Copy.State α
  start v := .flip v.1 [] v.2
  step := Copy.step
  out
    | .done a b => some (a,b)
    | _ => none
theorem copyT (a b : List α) :
    (copy α).Runs (Copy.time a.length) (a,b) (a,a++b) :=
  ⟨_,.exactT (Copy.both a b),rfl,rfl⟩
theorem cloneT (a : List α) :
    (copy α).Runs (Copy.time a.length) (a,[]) (a,a) :=
  ⟨_,.exactT (Copy.clone a),rfl,rfl⟩

inductive Move (α : Type) where
  | flip (x y z : List α)
  | save (x y : List α)
  | done (x : List α)
def move (α : Type) : Box (List α × List α) (List α) where
  S := Move α
  start v := .flip v.1 [] v.2
  step
    | .flip (x::s) y z => some (.flip s (x::y) z)
    | .flip [] y z => some (.save y z)
    | .save (x::s) y => some (.save s (x::y))
    | .save [] y => some (.done y)
    | _ => none
  out
    | .done x => some x
    | _ => none
theorem flipT (x y z : List α) :
    Within (move α).step (x.length+1) (Move.flip x y z) (.save (x.reverse ++ y) z) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem saveT (x y : List α) :
    Within (move α).step (x.length+1) (Move.save x y) (.done (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem moveT (x y : List α) : (move α).Runs (Copy.time x.length) (x,y) (x++y) := by
  have a := flipT x [] y
  have b := saveT x.reverse y
  rw [List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse] at b
  exact ⟨_,a.trans b,rfl,rfl⟩
def call (o : Weak.Port α) : Box Store (Store × Grid) :=
  ⟨α,o.send,o.next,o.take⟩
theorem callT {n w b U : ℕ} {o : Weak.Port α} {q : OracleQ n} {M : MatrixQ n}
    (ho : Weak.Contract o q w b U) (hm : WL.Sized b M) :
    (call o).Runs U (mcode w M) (mcode w M,reply (q M)) := ho M hm
end GraphRegularity.Gate.Trial
