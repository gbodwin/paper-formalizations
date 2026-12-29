import Spanning.SpokeInit
import Spanning.GeneralRead

namespace Spanning.Prepare
open RAM PairSet Regular Finset
variable {n : ℕ} {G : Graph (Vertex n)} {m : Mode} {c : Vertex n → Vertex n}
  {d : Tables n} {r : Records (Vertex n)}

def assemble (m : Mode) (c : Vertex n → Vertex n) (es : List (Edge n)) :
    Memory.CPU.Task (Tables n) :=
  let a := start c
  let b := consume m a.val es
  ⟨b.val,a.steps+b.steps⟩

theorem assemble_ok (s : Simple G) (a : Covered G c) (m : Mode)
    (es : List (Edge n)) (ok : ∀ e ∈ es, Link G e.1 e.2) :
    let q := assemble m c es
    Represents q.val c (build G m c es) ∧ ready (some q.val) ∧
      q.steps ≤ n*(25*height n+37)+es.length*(60*height n+73)+11 := by
  obtain ⟨v,p⟩ := start_table s a
  have t := v.consume_all (m := m) s es ok
  have cost := consume_time m (start c).val es
  refine ⟨t,t.ready,?_⟩
  simp only [assemble]
  omega

theorem same_bit {H : Heap} {S : Graph (Vertex n)} (q : Encodes H S) (e : Edge n) :
    read H e = read (table S) e :=
  Bool.eq_iff_iff.mpr ((q.exactBit e).trans (member S e).symm)

theorem Represents.same_query (h : Represents d c r) (m : Mode) (u v : Vertex n) :
    (check m d u v).val = (check m ⟨c,table r.edges,table r.dict⟩ u v).val := by
  simp only [check,Memory.CPU.seq_val,Memory.CPU.load,h.labels,(test_key ..).1,
    same_bit h.edges,same_bit h.pairs]

theorem layer_test {t : Table G m} (h : Represents d t.c t.data) (l : ℕ)
    (deg : Vertex n → ℕ) (u v : Vertex n) :
    (GeneralRead.atLayer m ⟨d,t.assigned,2*l⟩ u v (min (deg u) (deg v))).val =
      t.accepts deg l (key u v) := by
  rw [← GeneralRead.layer_eq]
  simp only [GeneralRead.atLayer,GeneralRead.pack,Memory.CPU.seq_val,h.same_query,
    (test_key ..).1,same_bit h.edges]
  rfl

end Spanning.Prepare
