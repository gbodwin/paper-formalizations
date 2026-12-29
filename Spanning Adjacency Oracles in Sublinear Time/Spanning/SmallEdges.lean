import Spanning.BucketSize

namespace Spanning.Multi
open Finset Color
variable {n δ : ℕ} {G : Graph (Vertex n)}

def smallEdges (G : Graph (Vertex n)) (δ : ℕ) :=
  G.filter fun e => min (deg G e.1) (deg G e.2) < δ

def star (G : Graph (Vertex n)) (δ : ℕ) (v : Vertex n) :=
  if deg G v < δ then (nb G v).image (key v) else ∅

theorem star_size (G : Graph (Vertex n)) (δ : ℕ) (v : Vertex n) :
    (star G δ v).card ≤ δ-1 := by
  unfold star
  split
  · rename_i h
    apply card_image_le.trans
    change deg G v ≤ δ-1
    omega
  · simp

theorem small_size (s : Simple G) (δ : ℕ) :
    (smallEdges G δ).card ≤ n*(δ-1) := by
  have incl : smallEdges G δ ⊆ univ.biUnion (star G δ) := by
    intro e he
    obtain ⟨eg,h⟩ := mem_filter.mp he
    have eq := canonical s eg
    rcases min_lt_iff.mp h with a|a
    · refine mem_biUnion.mpr ⟨e.1,mem_univ _,?_⟩
      rw [star,ite_eq_left a]
      exact mem_image.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,Or.inl eg⟩,eq⟩
    · refine mem_biUnion.mpr ⟨e.2,mem_univ _,?_⟩
      rw [star,ite_eq_left a]
      exact mem_image.mpr ⟨e.1,mem_filter.mpr ⟨mem_univ _,Or.inr eg⟩,(key_swap ..).trans eq⟩
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) fun i _ => star_size G δ i

theorem no_small (h : ∀ v, δ ≤ deg G v) :
    smallEdges G δ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact (not_lt_of_ge (le_min (h e.1) (h e.2))) (mem_filter.mp he).2

end Spanning.Multi
