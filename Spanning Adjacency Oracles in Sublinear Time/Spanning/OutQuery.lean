import Spanning.OutBuild
import Spanning.AdjacentRead

namespace Spanning.Out
open State PairSet Adjacency
variable {n : ℕ} {s : State (Vertex n)} {q : Table n}

def oracle (q : Table n) : RAM.Local n := ⟨q.heap,q.name⟩

theorem strong_eq (ok : Agrees q s) (u v : Vertex n) :
    RAM.answer (oracle q) u v = strong s u v := by
  obtain ⟨t,r,_,labels,heap⟩ := ok
  change (read q.heap (key u v) ||
    decide (q.name (key u v).1 ≠ q.name (key u v).2)) = s.query (key u v)
  rw [r.query_eq,labels]
  exact Bool.eq_iff_iff.mpr (by simp [State.query,heap.exactBit])

theorem oracle_ok (ok : Agrees q s) (I : Input n) :
    Answers (readSSS n) (oracle q) I (State.output I.graph s) := by
  constructor
  · intro u v
    change (I.adj u v && RAM.answer (oracle q) u v) = true ↔ _
    rw [strong_eq ok]
    exact weak_spec s I u v
  · intro u v h
    change RAM.answer (oracle q) u v = true ↔ _
    rw [strong_eq ok]
    exact strong_spec s I u v h

theorem output_safe (hn : 2 ≤ n) (es : List (Edge n))
    (ok : Agrees q (sweep start es)) : RAM.Readable (oracle q) := by
  obtain ⟨t,r,_,_,heap⟩ := ok
  have a := (sweep_spans es).1.forest_bound
  rw [Fintype.card_fin,r.saved] at a
  apply RAM.readable_of_addressable hn (x := ⟨oracle q,0,0⟩)
  refine ⟨?_,heap.raw⟩
  change q.heap.top ≤ _
  rw [heap.count]
  exact Nat.mul_le_mul_right _ (by omega)

end Spanning.Out
