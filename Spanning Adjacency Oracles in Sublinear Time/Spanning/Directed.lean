import Spanning.ShuffleScan
import Spanning.StreamPrice

namespace Spanning.Shuffle
open Finset
variable {n k : ℕ} {I : Input n} {t : Vertex n → List ℕ}

def emitEdges (o : Scan.Rows n) (vs : List (Vertex n)) :=
  vs.flatMap fun v => (o v).map fun x => (v,x)

def ordered (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) :=
  emitEdges (fun v => (sample I v k (t v)).out) (List.finRange n)

theorem directed (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) (e : Edge n) :
    e ∈ ordered I k t ↔ e.2 ∈ (sample I e.1 k (t e.1)).out.toFinset := by
  obtain ⟨v,x⟩ := e
  simp [ordered,emitEdges,List.mem_finRange]

theorem directed_size (o : Scan.Rows n) (b : ∀ v, (o v).length ≤ k) (vs : List (Vertex n)) :
    (emitEdges o vs).length ≤ vs.length*k := by
  induction vs with
  | nil => simp [emitEdges]
  | cons x xs ih =>
    simp only [emitEdges,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at ih ⊢
    exact (Nat.add_le_add (b x) ih).trans_eq (Nat.add_comm ..)

theorem ordered_size (a : ∀ v, t v ∈ tapes I v) (k : ℕ) :
    (ordered I k t).length ≤ n*k := by
  have h (v : Vertex n) : (sample I v k (t v)).out.length ≤ k := by
    rw [(sample_ok (a v) k).1,List.length_take]
    exact min_le_left .. 
  exact (directed_size _ h (List.finRange n)).trans_eq (by simp)

theorem ordered_ok (a : ∀ v, t v ∈ tapes I v) (k : ℕ) :
    ∀ e ∈ ordered I k t, Link I.graph e.1 e.2 := by
  intro e h
  rw [directed] at h
  exact (mem_filter.mp ((mem_powersetCard.mp (sample_ok (a e.1) k).2.2.2).1 h)).2

end Spanning.Shuffle
