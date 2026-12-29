import Spanning.OutEnergy

namespace Spanning.Out
open Finset Sampling State PairSet
variable {n : ℕ} {s t : State (Vertex n)} {e : Edge n}

structure Table (n : ℕ) where
  name : Vertex n → Vertex n
  rows : Vertex n → Row (Vertex n)
  heap : RAM.Heap

def Agrees (q : Table n) (s : State (Vertex n)) :=
  ∃ t : State (Vertex n), Represents s t ∧ Named t q.rows ∧
    q.name = t.label ∧ Encodes q.heap t.saved

def fresh (n : ℕ) : Table n := ⟨id,single,RAM.nilHeap⟩

theorem fresh_ok (n : ℕ) : Agrees (fresh n) start :=
  ⟨start,Represents.refl _,single_named,rfl,empty_encodes n⟩

def band (q : Table n) (e : Edge n) :=
  Nat.log 2 (min (q.rows (q.name e.1)).count (q.rows (q.name e.2)).count)

/-- The lower scale is read from the two stored counts. If both
rows lie at this scale, move the first one. -/
def rewriteRows (q : Table n) (b : ℕ) (e : Edge n) :=
  let m := (q.rows (q.name e.1)).count
  let side := decide (2^b ≤ m ∧ m < 2^(b+1))
  let u := if side then e.1 else e.2
  let v := if side then e.2 else e.1
  let xs := (q.rows (q.name u)).members
  let z := overwrite q.name (q.name v) xs
  let r := prepend xs (q.rows (q.name v))
  let table := fun i => if i=q.name v then r.1 else q.rows i
  (z.1,table,z.2+r.2)

theorem rows_exact {q : Table n} (ok : Named t q.rows) (names : q.name = t.label)
    (b : ℕ) (e : Edge n) :
    rewriteRows q b e = ((migration t q.rows b e).1.label,(migration t q.rows b e).2) := by
  simp only [rewriteRows,names,ok.size,decide_eq_true_eq,migration,sourceId,targetId,active]
  rfl

theorem band_eq {q : Table n} (rep : Represents s t) (ok : Named t q.rows)
    (names : q.name = t.label) (e : Edge n) :
    band q e = Nat.log 2 (s.smaller e) := by
  simp only [band,names,ok.size,smaller,mass,rep.block_eq]

end Spanning.Out
