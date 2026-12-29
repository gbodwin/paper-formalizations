import Spanning.Live

namespace Spanning.Memory
open Sampling
variable {V : Type} [DecidableEq V] {m : Live V} {r : Store V}

def fill (m : Live V) (base : V) (d : V → ℕ) (b : ℕ) : List V → Index V
| [] => fun _ => Packed.empty base
| x::xs =>
  let a := fill m base d b xs
  if isHere m b x then edit true a d x else a

theorem fill_eq (h : Models m r) (base : V) (d : V → ℕ) (b : ℕ) (xs : List V) :
    fill m base d b xs = populate base d (xs.filter (current r.table r.names b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [fill,active_eq h,List.filter_cons,ih,edit_eq]
    split <;> rfl

def refill (m : Live V) (base : V) (d : V → ℕ) (b : ℕ) (xs : List V) :=
  {m with index := fill m base d b xs}

theorem refill_ok (h : Models m r) (base : V) (d : V → ℕ) (b : ℕ) (xs : List V) :
    Models (refill m base d b xs) (Store.fresh base xs r.names r.table d b) :=
  ⟨h.1,h.2.1,fill_eq h base d b xs⟩

variable {n : ℕ}

def blank (base : Vertex n) : Live (Vertex n) :=
  ⟨id,init n base,fun _ => Packed.empty base⟩

def startLive (o : Machine.Order n) (d : Vertex n → ℕ) :=
  refill (blank o.base) o.base d 0 o.listed

theorem startLive_ok (o : Machine.Order n) (I : Input n) :
    Models (startLive o I.degree) (Machine.init I o).store := by
  let r : Store (Vertex n) := ⟨id,single,fun _ => Packed.empty o.base⟩
  have h : Models (blank o.base) r := ⟨rfl,init_ok _,rfl⟩
  exact refill_ok h o.base I.degree 0 o.listed

end Spanning.Memory
