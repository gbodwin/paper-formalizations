import Spanning.PrepView
import Spanning.EvenProd

namespace Spanning.Prepare
open Color Finset Regular Scan Shuffle
variable {n D C r : ℕ} {I : Input n} {m : Mode}

abbrev Tape (n : ℕ) := (Vertex n → ℕ) × (Vertex n → List ℕ)

def domain (I : Input n) (D : ℕ) := words (Vertex n) (range D) ×ˢ allTapes I

def decodeTape (I : Input n) (C r : ℕ) (p : Tape n) : Choices n :=
  (p.1,batch I (samples n C r) p.2)

theorem rank_law (I : Input n) (D C r : ℕ) :
    EvenMap (domain I D) (runs I.graph D C r) (decodeTape I C r)
      (∏ v, Shuffle.factor (I.degree v) (samples n C r)) :=
  (uniform_batch I (samples n C r)).add_left _

theorem enumerated (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) :
    stream (batch I k t) ⊆ ordered I k t := by
  intro e h
  rw [directed]
  exact in_stream.mp h

noncomputable def realize (I : Input n) (m : Mode) (D C r : ℕ) (p : Tape n) :=
  assemble m (labels I D C p.1) (ordered I (samples n C r) p.2)

noncomputable def incidences (I : Input n) (D C r : ℕ) (p : Tape n) :=
  (paintedRows I D C p.1).2 + ∑ v, (sample I v (samples n C r) (p.2 v)).queries

noncomputable def output (I : Input n) (m : Mode) (D C r : ℕ) (p : Tape n) :=
  response I.graph m (centers I.graph D C p.1) (ordered I (samples n C r) p.2)

theorem readers (m : Mode) (C r : ℕ) {p : Tape n} (leg : p ∈ domain I D) :
    let q := realize I m D C r p
    Decodes m I (some q.val) (output I m D C r p) ∧ q.steps ≤ budget n (samples n C r) := by
  have t := Fintype.mem_piFinset.mp (mem_product.mp leg).2
  have a : Covered I.graph (centers I.graph D C p.1) := spoke _ (reject n D C) _
  obtain ⟨h,_,b⟩ := assemble_ok I.simple a m _ (ordered_ok t (samples n C r))
  simp only [realize,labels_eq]
  refine ⟨decoded h,b.trans ?_⟩
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ordered_size t _)) _) _

end Spanning.Prepare
