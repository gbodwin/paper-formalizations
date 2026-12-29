import Spanning.PairGrow

namespace Spanning.Prepare
open RAM PairSet Regular Finset
variable {n : ℕ} {G : Graph (Vertex n)} {m : Mode} {c : Vertex n → Vertex n}
  {d : Tables n} {r : Records (Vertex n)}

structure Represents (d : Tables n) (c : Vertex n → Vertex n) (r : Records (Vertex n)) : Prop where
  labels : d.label = c
  edges : Encodes d.saved r.edges
  pairs : Encodes d.dict r.dict

theorem Represents.ready (h : Represents d c r) : Regular.ready (some d) := by
  intro y e
  cases e
  exact ⟨h.edges.safe,h.pairs.safe⟩

def known (m : Mode) (H : Heap) (e : Edge n) : Memory.CPU.Task Bool :=
  let z := testKey H e
  let y := testKey H e.swap
  ⟨match m with
   | .three => z.val
   | .five => z.val || y.val, z.steps+y.steps+2⟩

theorem known_exact {H : Heap} {S : Graph (Vertex n)} (h : Encodes H S)
    (m : Mode) (e : Edge n) : (known m H e).val = m.seen S e := by
  apply Bool.eq_iff_iff.mpr
  cases m <;> simp [known,Mode.seen,(test_key ..).1,h.exactBit]

theorem dir_eq (s : Simple G) {x y : Vertex n} (l : Link G x y) :
    chooseDir G x y = key x y := by
  rw [chooseDir]
  split
  · exact (canonical s (by assumption : (x,y) ∈ G)).symm
  · rename_i h
    rw [key_swap]
    exact (canonical s (l.resolve_left h)).symm

def keepOne (m : Mode) (d : Tables n) (e : Edge n) : Memory.CPU.Task (Tables n) :=
  let z := m.key d.label e.1 e.2
  let a := known m d.dict z
  if d.label e.1 = d.label e.2 ∨ a.val = true then ⟨d,a.steps+12⟩ else
    let p := addKey d.saved (key e.1 e.2)
    let q := addKey d.dict z
    ⟨⟨d.label,p.val,q.val⟩,a.steps+12+p.steps+q.steps⟩

theorem keep_cost (m : Mode) (d : Tables n) (e : Edge n) :
    (keepOne m d e).steps ≤ 60*height n+68 := by
  have u := key_cost d.saved (key e.1 e.2)
  have v := key_cost d.dict (m.key d.label e.1 e.2)
  cases m <;> simp only [keepOne,known,(test_key ..).2] <;> split <;> dsimp only <;> omega

theorem Represents.step (h : Represents d c r) (s : Simple G) {e : Edge n}
    (l : Link G e.1 e.2) : Represents (keepOne m d e).val c (record G m c r e) := by
  simp only [keepOne,h.labels,known_exact h.pairs,record,dir_eq s l]
  split
  · exact h
  · exact ⟨rfl,h.edges.add _,h.pairs.add _⟩

end Spanning.Prepare
