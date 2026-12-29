import Spanning.ScanRows
import Spanning.Sparse
import Mathlib.Data.List.Permutation

namespace Spanning.Scan
open Finset Color Multi
variable {n : ℕ} {G : Graph (Vertex n)}

noncomputable def sequenceAt (G : Graph (Vertex n)) (l : ℕ) (v : Vertex n) :=
  if volume G ≤ n*l^2 then { (univ : Finset (Vertex n)).toList }
  else (nb G v).toList.permutations.toFinset

noncomputable def orders (G : Graph (Vertex n)) (b : ℕ) :=
  Fintype.piFinset fun i : Axis G b => Fintype.piFinset (sequenceAt G (ellAt G b i))

theorem orders_live (G : Graph (Vertex n)) (b : ℕ) : (orders G b).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  apply Fintype.piFinset_nonempty.mpr
  intro v
  unfold sequenceAt
  split
  · exact singleton_nonempty _
  · exact ⟨(nb G v).toList,List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩

theorem orders_full {b : ℕ} {o : Axis G b → Rows n} (h : o ∈ orders G b) (i : Axis G b) :
    Full G (o i) := by
  intro v x e
  have a := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) v
  unfold sequenceAt at a
  split at a
  · rw [mem_singleton.mp a]
    simp
  · exact (List.perm_of_mem_permutations (List.mem_toFinset.mp a)).mem_iff.mpr
      (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,e⟩))

end Spanning.Scan
