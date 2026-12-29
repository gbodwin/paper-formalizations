import Spanning.OutTable
import Spanning.MergeAll

namespace Spanning.Out
open Sampling State PairSet
variable {n : ℕ} {s : State (Vertex n)} {q : Table n} {e : Edge n}

/-- The fixed charge covers the scale search by doubling, the reads
and writes of headers and the dictionary operation. The variable charge
counts traversal, relabeling and prepending for the chosen row. -/
def stepPrice (n : ℕ) := 120+60*height n

def combineRows (q : Table n) (e : Edge n) : Memory.CPU.Task (Table n) :=
  let r := rewriteRows q (band q e) e
  let a := addKey q.heap e
  ⟨⟨r.1,r.2.1,a.val⟩,80+30*height n + a.steps+20*r.2.2⟩

theorem combine_ok (ok : Agrees q s) (ne : s.label e.1 ≠ s.label e.2) :
    let z := combineRows q e
    Agrees z.val (s.merge e) ∧
      energy s*40+z.steps ≤ energy (s.merge e)*40+stepPrice n := by
  obtain ⟨t,rep,named,names,heap⟩ := ok
  have he := scale_ok ne
  have moved := rep.move he
  have b := band_eq rep named names e
  rw [← b] at he moved
  let m := migration t q.rows (band q e) e
  obtain ⟨eq,valid,writes⟩ := named.migrate moved
  have a : Represents (s.merge e) m.1 := by
    unfold m
    rw [eq]
    exact rep.physical_step _ _
  have f : Encodes (addKey q.heap e).val m.1.saved := heap.add e
  have change := energy_step he
  rw [← rep.leaving_eq] at writes
  have limit := key_cost q.heap e
  simp only [combineRows,rows_exact named names]
  refine ⟨⟨m.1,a,valid,rfl,f⟩,?_⟩
  unfold stepPrice
  omega

def advance (s : State (Vertex n)) (e : Edge n) :=
  if s.label e.1 = s.label e.2 then s else s.merge e

def updateTable (q : Table n) (e : Edge n) : Memory.CPU.Task (Table n) :=
  if q.name e.1 = q.name e.2 then ⟨q,6⟩ else combineRows q e

theorem update_ok (ok : Agrees q s) (e : Edge n) :
    let z := updateTable q e
    Agrees z.val (advance s e) ∧
      energy s*40+z.steps ≤ energy (advance s e)*40+stepPrice n := by
  have eq : q.name e.1 = q.name e.2 ↔ s.label e.1 = s.label e.2 := by
    obtain ⟨_,rep,_,names,_⟩ := ok
    rw [names]
    exact (rep.labels ..).symm
  by_cases ne : s.label e.1 = s.label e.2
  · simp only [advance,updateTable,eq,ne,ite_true]
    exact ⟨ok,by unfold stepPrice; omega⟩
  · simp only [advance,updateTable,eq,ne,ite_false]
    exact combine_ok ok ne

end Spanning.Out
