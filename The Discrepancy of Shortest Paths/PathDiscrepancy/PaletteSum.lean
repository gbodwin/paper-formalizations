import PathDiscrepancy.Palette

/-! Exact row sums for the executable palette. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

theorem Cover.palette_sum
    (h : Cover P Y k C) (hc : Contiguous P) (d : List V → V → Bool)
    (coin : List V ⊕ V → Bool) :
    ∀ p : List V, linearAnswer Y p.toFinset (palette C List.toFinset d coin) =
      signedSum (blockTerms C Y p) (coeff d p) coin := by
  obtain ⟨onBlock,outside⟩ := palette_spec C List.toFinset d coin
    (fun _ hb _ ha ne => h.disjoint hb ha ne)
  intro p
  let F := fun b : List V => p.toFinset ∩ b.toFinset
  have domain : Y ∩ p.toFinset = C.biUnion F ∪ ((Y ∩ p.toFinset) \ occupied C) := by
    ext x
    have sx : x ∈ occupied C → x ∈ Y := fun e => h.inside e
    have iff : x ∈ C.biUnion F ↔ x ∈ p.toFinset ∧ x ∈ occupied C := by
      simp only [mem_biUnion, F, mem_inter, occupied]
      grind
    rw [mem_union, iff, mem_sdiff, mem_inter]
    tauto
  have sep : Disjoint (C.biUnion F) ((Y ∩ p.toFinset) \ occupied C) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp hx).2⟩)
  have pair : (C : Set (List V)).PairwiseDisjoint F := by
    intro b hb e he ne
    exact (h.disjoint hb he ne).mono inter_subset_right inter_subset_right
  rw [linearAnswer_eq, domain, sum_union sep, sum_biUnion pair, signedSum, blockTerms, sum_disjSum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have nd : (retain p.toFinset b).Nodup := (h.lengths hc b hb).1.filter _
    change _ = score (d b) (retain p.toFinset b) * sign (coin (.inl b))
    rw [score, ← List.sum_toFinset _ nd, retain_toFinset, sum_mul]
    exact sum_congr rfl fun x hx => onBlock b hb x (mem_inter.mp hx).2
  · refine sum_congr rfl fun x hx => ?_
    simp [coeff, outside x (mem_sdiff.mp hx).2]

namespace Edges
theorem palette_sum (h : Cover P Y k C) (hc : Undirected P) (d : List V → Sym2 V → Bool)
    (coin : List V ⊕ Sym2 V → Bool) (R : Finset (Sym2 V)) :
    ∀ q : List V, linearAnswer R (row q) (palette C row d coin) =
      signedSum (terms C R q) (weight d R q) coin := by
  obtain ⟨onBlock,off⟩ := palette_spec C row d coin
    (fun _ hb _ ha ne => separated h hb ha ne)
  intro q
  let F := fun b : List V => row q ∩ (R ∩ row b)
  have domain : R ∩ row q = C.biUnion F ∪ ((R ∩ row q) \ ground C) := by
    ext x
    have iff : x ∈ C.biUnion F ↔ x ∈ row q ∧ x ∈ R ∧ x ∈ ground C := by
      simp only [mem_biUnion,F,mem_inter,ground]
      grind
    rw [mem_union,iff,mem_sdiff,mem_inter]
    tauto
  have sep : Disjoint (C.biUnion F) ((R ∩ row q) \ ground C) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp (mem_inter.mp hx).2).2⟩)
  have pair : (C : Set (List V)).PairwiseDisjoint F := by
    intro b hb e he ne
    exact (separated h hb he ne).mono (inter_subset_right.trans inter_subset_right)
      (inter_subset_right.trans inter_subset_right)
  rw [linearAnswer_eq,domain,sum_union sep,sum_biUnion pair,signedSum,terms,sum_disjSum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have nd : (retain (row q) (retain R (edges b))).Nodup :=
      ((simple (h.lengths hc.1 b hb).1).filter _).filter _
    change _ = score (d b) (retain (row q) (retain R (edges b))) * sign (coin (.inl b))
    rw [score,← List.sum_toFinset _ nd,retain_toFinset,retain_toFinset,sum_mul]
    exact sum_congr rfl fun x hx => onBlock b hb x (mem_inter.mp (mem_inter.mp hx).2).2
  · refine sum_congr rfl fun x hx => ?_
    simp [weight,off x (mem_sdiff.mp hx).2]

end Edges
end PathDiscrepancy
