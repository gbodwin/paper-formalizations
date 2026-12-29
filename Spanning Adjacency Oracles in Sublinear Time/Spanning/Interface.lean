import Spanning.Oracle
import Spanning.Groups

namespace Spanning.Input
open Finset Sampling
variable {n : ℕ} (I : Input n) (u : Vertex n)

/-- The list order is unrestricted. The key stores canonical pairs. -/
theorem key_inj : Function.Injective (key u) := by
  intro x y h
  obtain ⟨lo,hi⟩ := Prod.mk.inj h
  change min u x = min u y at lo
  change max u x = max u y at hi
  rcases le_total u x with a|a <;> rcases le_total u y with b|b
  · simpa only [max_eq_right a,max_eq_right b] using hi
  · rw [min_eq_left a,min_eq_right b] at lo
    rw [max_eq_right a,max_eq_left b] at hi
    exact hi.trans lo
  · rw [min_eq_right a,min_eq_left b] at lo
    rw [max_eq_left a,max_eq_right b] at hi
    exact lo.trans hi
  · simpa only [min_eq_right a,min_eq_right b] using lo

theorem incident :
    (I.neighbors u).toFinset.image (key u) =
    I.graph.filter fun e => u = e.1 ∨ u = e.2 := by
  ext e
  constructor
  · intro h
    obtain ⟨v,mem,rfl⟩ := mem_image.mp h
    have g := (I.exactList u v).mp (List.mem_toFinset.mp mem)
    apply mem_filter.mpr
    refine ⟨g,?_⟩
    unfold key
    rcases le_total u v with a|a
    · exact Or.inl (min_eq_left a).symm
    · exact Or.inr (max_eq_left a).symm
  · intro h
    obtain ⟨g,eq⟩ := mem_filter.mp h
    have can := canonical I.simple g
    rcases eq with rfl | rfl
    · exact mem_image.mpr ⟨e.2,List.mem_toFinset.mpr ((I.exactList _ _).mpr (by rw [can]; exact g)),can⟩
    · rw [← key_swap] at can
      exact mem_image.mpr ⟨e.1,List.mem_toFinset.mpr ((I.exactList _ _).mpr (by rw [can]; exact g)),can⟩

theorem valence_eq : valence I.graph u = I.degree u := by
  unfold valence degree
  rw [← I.incident u,card_image_of_injective _ (key_inj u)]
  exact List.toFinset_card_of_nodup (I.unique u)

theorem degree_small : I.degree u < n := by
  have mem : u ∉ (I.neighbors u).toFinset := by
    intro h
    have g := (I.exactList u u).mp (List.mem_toFinset.mp h)
    have lt := I.simple _ g
    simp [key] at lt
  have upper := card_le_univ (insert u (I.neighbors u).toFinset)
  rw [card_insert_of_notMem mem,List.toFinset_card_of_nodup (I.unique u),
    show Fintype.card (Vertex n) = n from Fintype.card_fin _] at upper
  exact upper

theorem entry_inj (i j : Fin (I.degree u))
    (eq : key u ((I.neighbors u).get i) = key u ((I.neighbors u).get j)) : i = j :=
  (List.nodup_iff_injective_get.mp (I.unique u)) (key_inj u eq)

theorem entry_onto (e : Vertex n × Vertex n) (g : e ∈ I.graph) (endp : u = e.1 ∨ u = e.2) :
    ∃ i : Fin (I.degree u), key u ((I.neighbors u).get i) = e := by
  have h : e ∈ (I.neighbors u).toFinset.image (key u) := by
    rw [I.incident]
    exact mem_filter.mpr ⟨g,endp⟩
  obtain ⟨v,mem,rfl⟩ := mem_image.mp h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mem)
  exact ⟨i,rfl⟩

end Spanning.Input
