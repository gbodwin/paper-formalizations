import SubsetFT.EntryPrice
namespace SubsetFT.Intersection
open Scale Review Select Std Overlap
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost 7 A}
variable {q : V → V}

abbrev actual (w W : Cost 7 A) (q : V → V) := common edge w 0 upper lower W q

/-- Every auxiliary shortest-path tree has exactly these two oriented
edges. Both survive intersection by endpoints and price. -/
theorem forced (pos : Positive edge w) (price : Prices edge w 0 upper lower W)
    (o : Out (J w) (tree (J w) q) W 0) :
    ∀ i j, actual w W q i j ↔ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
  obtain ⟨arcs,same,pj⟩ := exactGraph pos price
  have e := (arcs 0 4).mpr (.inl ⟨rfl,rfl⟩)
  have f := (arcs 4 3).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have through : ∀ i d, Walk (tree (J w) q) W 0 i d → i = 0 ∨ q 4 = 0 := by
    intro i d h
    induction h with
    | nil => exact .inl rfl
    | @step u v _ _ g ih =>
      right
      rcases ih with rfl|h
      · rcases (arcs _ _).mp g.1 with ⟨_,rfl⟩|⟨a,_⟩|⟨a,_⟩
        · exact g.2
        · contradiction
        contradiction
      exact h
  have last : ∀ i d, Walk (tree (J w) q) W 0 i d → i = 3 → q 3 = 4 := by
    intro i d h
    cases h with
    | nil => intro eq; contradiction
    | @step u v _ _ g =>
      rintro rfl
      rcases (arcs _ _).mp g.1 with ⟨_,a⟩|⟨rfl,_⟩|⟨_,a⟩
      · contradiction
      · exact g.2
      contradiction
  obtain ⟨d,b⟩ := shortest pj (.step (singleArc e) f)
  have p4 := (through _ d (o.2 b)).resolve_left (by decide)
  have p3 := last _ d (o.2 b) rfl
  intro i j
  constructor
  · intro h
    rcases (arcs i j).mp h.1.1 with a|a|⟨rfl,rfl⟩
    · exact .inl a
    · exact .inr a
    exact False.elim ((show (0:V) ≠ 3 by decide) (p4.symm.trans h.1.2))
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨⟨e,p4⟩,same 0 4 e⟩
  exact ⟨⟨f,p3⟩,same 4 3 f⟩

theorem sharp (pos : Positive edge w) (price : Prices edge w 0 upper lower W)
    (o : Out (J w) (tree (J w) q) W 0) :
    (∀ i, incident (actual w W q) i ↔ i = 0 ∨ lower i) ∧
    ¬(∀ i, incident (actual w W q) i → lower i) ∧
    AtMost true (actual w W q) 2 ∧ AtLeast true (actual w W q) 2 := by
  have exactEdges := forced pos price o
  have both := (exactEdges 0 4).mpr (.inl ⟨rfl,rfl⟩)
  have other := (exactEdges 4 3).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨?_,fun sub => (show ¬lower 0 by decide) (sub 0 ⟨4,.inl both⟩),?_,?_⟩
  · intro i
    simp only [incident,exactEdges]
    revert i
    decide
  · exact oneTree (G:=edge) (w:=w) (s:=0) (U:=upper) (O:=lower) (q:=q)
      (fun _ _ h => h.1) [3,4] (by decide)
  intro L cover
  have firstMem := (cover both).resolve_right (fun h => Bool.noConfusion h.1)
  have secondMem := (cover other).resolve_right (fun h => Bool.noConfusion h.1)
  have sub : ([(0,4),(4,3)] : Edges 7) ⊆ L := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact firstMem
    exact secondMem
  exact (show ([(0,4),(4,3)] : Edges 7).Nodup by decide).length_le_of_subset sub

end SubsetFT.Intersection
