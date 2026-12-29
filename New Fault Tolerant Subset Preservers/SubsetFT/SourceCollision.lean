import SubsetFT.ForcedEntry
namespace SubsetFT.Intersection
open Scale Review Select Std Overlap
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost 7 A}
variable {q : V → V}

/-- At the actual offshoot vertices, *all* admissible auxiliary costs
coincide with the original ones. Prices at other destinations do not matter. -/
theorem witness (pos : Positive edge w) :
    ∃ W q, Prices edge w 0 upper lower W ∧ Out (J w) (tree (J w) q) W 0 ∧
      actual w W q 0 4 ∧ W 0 4 = w 0 4 ∧
      (∀ i, incident (actual w W q) i ↔ i = 0 ∨ lower i) ∧
      ¬(∀ i, incident (actual w W q) i → lower i) ∧
      AtMost true (actual w W q) 2 ∧ AtLeast true (actual w W q) 2 := by
  obtain ⟨W,h⟩ := prices (G:=edge) (O:=lower) w 0 upper (by decide)
  obtain ⟨q,o⟩ := makeTree (exactGraph pos h).2.2 0
  have e := (forced pos h o 0 4).mpr (.inl ⟨rfl,rfl⟩)
  exact ⟨W,q,h,o,e,e.2.2,sharp pos h o⟩

/-- Lines 478–485 include all nonfinal indices of Q. Here x=2 is
followed by 5 in Q. No route membership test is part of that union. -/
theorem counterexample :
    wt 0 4 = 5 ∧
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (w : Cost 7 B),
    Positive edge w ∧ MetricSymm edge w ∧ projects edge wt w ∧ Unique edge w ∧
    (∀ H, Sub H edge → Consistent (Pick H w)) ∧ Out edge (tree edge parent) w 0 ∧
    (2 : V) ∈ first ∧ label 2 = 6 ∧
    2*(branch edge w 0 parent 3).length ≤ (branch edge w 0 parent 2).length ∧
    Next (Below edge w 0 parent) 2 5 6 ∧
    (fun i => ¬Below edge w 0 parent 2 i) = upper ∧
    side (Below edge w 0 parent) 2 5 = lower ∧
    ∃ W q, Prices edge w 0 upper lower W ∧ Out (J w) (tree (J w) q) W 0 ∧
      actual w W q 0 4 ∧ W 0 4 = w 0 4 ∧
      (∀ i, incident (actual w W q) i ↔ i = 0 ∨ lower i) ∧
      ¬(∀ i, incident (actual w W q) i → lower i) ∧
      AtMost true (actual w W q) 2 ∧ AtLeast true (actual w W q) 2 := by
  obtain ⟨B,z,ad,le,sc,w,pos,sy,proj,un,c⟩ := theorem11 graph.2.1
  obtain ⟨nx,hu,ho,_⟩ := regions pos proj
  refine ⟨by decide,B,z,ad,le,sc,w,pos,sy graph.1,proj,un,c,out pos proj,
    by decide,by decide,?_,nx,hu,ho,witness pos⟩
  rw [partitionSize pos proj,partitionSize pos proj]
  exact Overlap.partition.2.2.2.2.2.2.2.1

end SubsetFT.Intersection
