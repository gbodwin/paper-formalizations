import Spanning.FiniteChange

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b : ℕ} {a : Live (Vertex n)}

def Tags (L : ℕ) (a : Live (Vertex n)) :=
  ∀ x, Fits L (a.table.count x)

def inside (a : Live (Vertex n)) (lo up : W L) (x : Vertex n) : CPU.Task Bool :=
  let c := enc L (a.table.count (a.names x))
  ⟨decide (lo.val ≤ c.val ∧ c.val < up.val),5⟩

theorem inside_eq (h : Tags L a) (lo up : W L) (x : Vertex n) :
    inside a lo up x = CPU.check a lo.val up.val x := by
  have p := exact_enc (h (a.names x))
  by_cases t : a.table.count (a.names x) < lo.val
  · apply task_ext <;> simp [inside,p,CPU.check,test,load,lt,t,not_le.mpr t]
  · apply task_ext <;> simp [inside,p,CPU.check,test,load,lt,t,le_of_not_gt t]

def insertSlots (a : Live (Vertex n)) (base : Vertex n)
    (d : Vertex n → ℕ) (lo up : W L) : List (Vertex n) → CPU.Task (Index (Vertex n))
| [] => reset L base
| x::xs => do
  let r ← insertSlots a base d lo up xs
  iterate
  let ok ← inside a lo up x
  let act ← test ok
  if act then adjust L true r d x else pure r

theorem insert_slots (h : Limits n L R) (z : Tags L a) (base : Vertex n)
    (I : Input n) (lo up : W L) (left : lo.val = 2^b) (right : up.val = 2^(b+1))
    (xs : List (Vertex n)) (le : xs.length ≤ n) :
    insertSlots a base I.degree lo up xs = fillLoop L a base I.degree (2^b) (2^(b+1)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at le
    have s : ∀ y, I.degree y < 2^L := fun y => (I.degree_small y).trans_le h.basic.2.2.1
    have r := fill_rows a base h.nLarge (I.degree_small) b xs (by omega)
    apply task_ext <;>
      simp only [insertSlots,fillLoop,seq_steps,seq_val,ih (by omega),inside_eq z,left,right,
        (fill_spec a base _ s b xs).1]
    all_goals split <;> first | rfl | rw [adjust_push h r le]

end Spanning.Memory.Register
