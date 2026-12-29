import Spanning.LevelOrdered
import Spanning.ShuffleScan

namespace Spanning.Levels
open Shuffle Finset
variable {n : ℕ} {I : Input n} {v : Vertex n} {t : List ℕ}

def selected (k : ℕ) (t : List ℕ) :=
  Shuffle.read some id 0 (fun _ => false) (t.take k)

theorem selected_ok (h : t ∈ Shuffle.tapes I v) (k : ℕ) :
    let d := I.degree v
    let q := selected k t
    q.out = (emit (List.range d) t).take k ∧ q.mem = id ∧
      q.queries = min k d ∧ q.out.length = min k d ∧ ∀ i ∈ q.out, i < d := by
  intro d q
  have z : t ∈ rolls (List.range d).length (List.range d).length := by
    rw [List.length_range]
    exact h
  have a : Mirrors some id 0 (List.range d) := by
    intro i hi
    simp
  have b := read_ok a (fun _ => false) z k
  dsimp only at b
  rw [no_stop] at b
  have e : q.out = (emit (List.range d) t).take k := b.1
  have p := emit_perm z
  have len : q.out.length = min k d := by rw [e,List.length_take,p.length_eq,List.length_range]
  refine ⟨e,b.2.1,b.2.2.trans len,len,?_⟩
  intro i hi
  rw [e] at hi
  exact List.mem_range.mp (p.mem_iff.mp (List.mem_of_mem_take hi))

theorem shrink (d k : ℕ) (xs : List ℕ) (le : d ≤ k) (ok : ∀ i ∈ xs, i < d) :
    positions 0 k xs = positions 0 d xs := by
  have r : List.range' 0 k = List.range' 0 d ++ List.range' d (k-d) := by
    simpa [Nat.add_sub_of_le le] using
      (List.range'_append_1 (s := 0) (m := d) (n := k-d)).symm
  unfold positions
  rw [r,List.filter_append]
  have e : (List.range' d (k-d)).filter (fun i => decide (i ∈ xs)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hi
    intro a
    exact (Nat.not_lt_of_ge (Nat.le_add_right d _)) (ok _ (of_decide_eq_true a))
  rw [e,List.append_nil]

end Spanning.Levels
