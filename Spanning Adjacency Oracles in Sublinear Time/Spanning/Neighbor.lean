import Spanning.GroupMean

namespace Spanning.Random
open Finset Sampling
variable {n b : ℕ} {I : Input n} {s : State (Vertex n)} {x : Vertex n}

def readEdge (I : Input n) (x : Vertex n) (z : ℕ) :=
  if hz : z < I.degree x then key x ((I.neighbors x).get ⟨z,hz⟩) else key x x

theorem incident_mem (I : Input n) (hx : x ∈ vertices s b)
    {z : ℕ} (hz : z < I.degree x) :
    readEdge I x z ∈ (State.pool I.graph s b).filter fun e => x = e.1 ∨ x = e.2 := by
  have a : readEdge I x z ∈ (I.neighbors x).toFinset.image (key x) := by
    rw [readEdge,dite_eq_left hz]
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.get_mem ..),rfl⟩
  rw [I.incident] at a
  obtain ⟨g,h⟩ := mem_filter.mp a
  have act := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨g,?_⟩,h⟩
  rcases h with eq|eq
  · exact .inl (eq ▸ act)
  · exact .inr (eq ▸ act)

theorem adjacency_sum (I : Input n) (hx : x ∈ vertices s b) (f : Edge n → ℚ) :
    mean (I.degree x) (fun z => f (readEdge I x z)) =
      ∑ e ∈ State.pool I.graph s b, if x = e.1 ∨ x = e.2 then f e/I.degree x else 0 := by
  rw [← sum_filter,sum_rat_div,mean]
  congr 1
  apply sum_bij (fun z _ => readEdge I x z)
  · exact fun _ h => incident_mem I hx (mem_range.mp h)
  · intro i hi j hj eq
    rw [readEdge,readEdge,dite_eq_left (mem_range.mp hi),dite_eq_left (mem_range.mp hj)] at eq
    exact congrArg Fin.val (I.entry_inj x _ _ eq)
  · intro e he
    obtain ⟨g,h⟩ := mem_filter.mp he
    obtain ⟨i,eq⟩ := I.entry_onto _ e (mem_filter.mp g).1 h
    exact ⟨i,mem_range.mpr i.isLt,by rw [readEdge,dite_eq_left i.isLt];exact eq⟩
  · exact fun _ _ => rfl

end Spanning.Random
