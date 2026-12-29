import Spanning.ShuffleRun
import Spanning.EarlyScan

namespace Spanning.Shuffle
open Scan Finset Multi Color
variable {n : ℕ} {I : Input n} {v : Vertex n} {t : List ℕ}

def tapes (I : Input n) (v : Vertex n) := rolls (I.degree v) (I.degree v)
def listing (I : Input n) (v : Vertex n) (t : List ℕ) := emit (I.neighbors v) t

theorem identity (I : Input n) (v : Vertex n) : Mirrors (I.entry v) id 0 (I.neighbors v) := by
  intro i h
  simp only [Input.entry,id_eq,zero_add,List.getElem?_eq_getElem h]

theorem exact_orders (I : Input n) (v : Vertex n) :
    (tapes I v).image (listing I v) = (nb I.graph v).toList.permutations.toFinset ∧
      Set.InjOn (listing I v) (tapes I v) := by
  refine ⟨?_,emit_inj (I.unique v)⟩
  change (rolls (I.neighbors v).length (I.neighbors v).length).image (emit (I.neighbors v)) = _
  rw [uniform (I.unique v),as_set (I.unique v),rows_match]
  rfl

def sample (I : Input n) (v : Vertex n) (k : ℕ) (t : List ℕ) :=
  read (I.entry v) id 0 (fun _ => false) (t.take k)

theorem no_stop {V : Type} (xs : List V) : through (fun _ => false) xs = xs := by
  induction xs <;> simp_all [through]

theorem sample_ok (ok : t ∈ tapes I v) (k : ℕ) :
    let q := sample I v k t
    q.out = (listing I v t).take k ∧ q.mem = id ∧ q.queries = min k (I.degree v) ∧
    q.out.toFinset ∈ draw (nb I.graph v) k := by
  have h := read_ok (identity I v) (fun _ => false) ok k
  have p := emit_perm (xs := I.neighbors v) ok
  dsimp only at h
  rw [no_stop] at h
  refine ⟨h.1,h.2.1,h.2.2.trans ?_,?_⟩
  · rw [h.1,List.length_take,p.length_eq]
    rfl
  · have e := row_safe (I.unique v) k ok
    rw [row,lazy_take] at e
    rwa [sample,h.1,rows_match]

theorem sample_count {k : ℕ} {A : Finset (Vertex n)} (ok : A ∈ draw (nb I.graph v) k) :
    ((tapes I v).filter fun t => (sample I v k t).out.toFinset = A).card =
      (min k (I.degree v)).factorial * (I.degree v-min k (I.degree v)).factorial := by
  rw [rows_match] at ok
  refine Eq.trans (congrArg Finset.card (filter_congr ?_)) (row_count (I.unique v) ok)
  intro t h
  rw [(sample_ok h k).1,row,lazy_take]
  rfl

end Spanning.Shuffle
