import UniqueShortestPaths.Minimality
import UniqueShortestPaths.Directions

/-! Simultaneous restrictions from printed page 4. Minimality is
taken in the original vertex set, while the two images are tested
in the target. No shadow-safety assumption is imposed. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Set Surface
open scoped Classical
universe u v w
variable {I : Type u} {V : Type v} {S : I → Path V}
  {J U : Type*} {A B : J → Path U}

structure RegularFaces (A B : J → Path U) : Prop where
  colorful : ∀ j, (A j).Simple ∧ 3 ≤ (A j).nodes.length
  gray : ∀ j, (B j).Simple ∧ 3 ≤ (B j).nodes.length
  ordinary : ∀ s t : Side A, Unordered (label A s) (label A t) → s = t

theorem map_range (f : U → V) :
    imagePaths A f = (fun p : Path U => p.relabel f) '' range A :=
  Set.range_comp _ _

theorem map_both (f : U → V) :
    saturate (imagePaths A f) = (fun p : Path U => p.relabel f) '' saturate (range A) := by
  rw [saturate_range A]
  ext p
  simp only [saturate,mem_ofPred_eq,imagePaths,mem_image,mem_range]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,h⟩)
    · exact ⟨_,⟨(false,i),rfl⟩,rfl⟩
    have he : (A i).reverse.relabel f = ((A i).relabel f).reverse := Path.nodes_inj (by simp)
    exact ⟨_,⟨(true,i),rfl⟩,by rw [show both A (true,i) = (A i).reverse from rfl,he,h,Path.reverse_reverse]⟩
  rintro ⟨_,⟨⟨_|_,i⟩,rfl⟩,rfl⟩
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨i,Path.nodes_inj (by simp [both])⟩

variable [Fintype I] [Fintype V]

theorem witness (hs : ∀ i, (S i).Simple) (hc : Consistent S) (hn : ¬ Strong S) :
    ∃ (W : Type v) (g : Gluing.{max u v,v} W) (f : g.Vertices → V),
      RegularFaces g.colorful g.gray ∧ ¬ Smaller.{max u v,max u v} (range g.colorful) ∧
      ¬ USmaller.{max u v,max u v} (range g.colorful) ∧
      imagePaths g.colorful f ⊆ range S ∧ ∃ r ∈ imagePaths g.gray f, r ∉ range S := by
  let L := {i : I // 3 ≤ (S i).nodes.length}
  let T := fun i : L => S i.val
  have ht : ¬ Strong T := by
    intro h
    apply hn
    apply (Reduction.discard_short hs hc).mpr
    apply theorem_1_4 ((strong_range T).mpr h)
    apply Subsystem.refl.subset
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨n,inst,W,g,y,f,h,hp,hq,hl,hr⟩ := assemble
    (S := T) (fun i => hs i.val) (fun i j => hc i.val j.val) (fun i => i.property) ht
  have hb : Full g.pairing.lifted y :=
    ⟨h,linked g,fun i => (hl i).1,fun i => (hl i).2,used g⟩
  refine ⟨W,g,f,⟨hl,hr,h.unique⟩,hb.minimal,hb.uminimal,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hp i
    exact ⟨j.val,hj⟩
  obtain ⟨k⟩ := g.inhabited
  refine ⟨_,⟨k,rfl⟩,?_⟩
  rintro ⟨i,hi⟩
  have hi' : 3 ≤ (S i).nodes.length := by
    rw [hi,Path.relabel_nodes,List.length_map]; exact (hr k).2
  exact hq k ⟨⟨i,hi'⟩,hi⟩

/-- The directed version of the simultaneous restriction on p. 4.
The forward test still excludes both projected colors. -/
theorem directed (S : I → Path V) :
    Strong S ↔ (∀ i, (S i).Simple) ∧ Consistent S ∧
      ∀ (J U E X : Type (max u v)) [TopologicalSpace X] (A B : J → Path U)
        (d : Decomposition J U E X), d.Directed A B → range A ≠ range B →
        RegularFaces A B → ¬ Smaller.{max u v,max u v} (range A) →
        ∀ f : U → V, imagePaths A f ≠ imagePaths B f →
          ¬ Subsystem (range S) (imagePaths A f) ∧ ¬ Subsystem (range S) (imagePaths B f) := by
  constructor
  · intro h
    obtain ⟨hs,hc,ha⟩ := (geometry_1_10 S).mp h
    exact ⟨hs,hc,fun _ _ _ _ _ _ _ d ho hd _ _ => ha _ _ _ _ _ _ d ho hd⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨W,g,f,hr,hm,_,hi,r,hg,ho⟩ := witness hs hc hn
  have hd : imagePaths g.colorful f ≠ imagePaths g.gray f := fun e => ho (hi (e.symm ▸ hg))
  have hne : range g.colorful ≠ range g.gray := by
    intro e; exact hd (by rw [map_range,map_range,e])
  have h := g.ordered_surface
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    (g.cells.recover h) hne hr hm f hd).1 (.subset .refl hi)

/-- The same conclusion for 1.13, with geometric side uniqueness
and minimality both taken modulo reversal. -/
theorem undirected (S : I → Path V) :
    UndirectedStrong S ↔ (∀ i, (S i).Simple) ∧ Consistent (both S) ∧
      ∀ (J U E X : Type (max u v)) [TopologicalSpace X] (A B : J → Path U)
        (d : Decomposition J U E X), d.Unoriented A B →
        saturate (range A) ≠ saturate (range B) →
        RegularFaces A B → ¬ USmaller.{max u v,max u v} (range A) →
        ∀ f : U → V, saturate (imagePaths A f) ≠ saturate (imagePaths B f) →
          ¬ USubsystem (range S) (imagePaths A f) ∧ ¬ USubsystem (range S) (imagePaths B f) := by
  constructor
  · intro h
    obtain ⟨hs,hc,ha⟩ := (geometry_1_13 S).mp h
    exact ⟨hs,hc,fun _ _ _ _ _ _ _ d ho hd _ _ => ha _ _ _ _ _ _ d ho hd⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  have hs' : ∀ j, (both S j).Simple := by
    rintro ⟨_|_,i⟩
    · exact hs i
    exact (Path.simple_reverse _).mpr (hs i)
  obtain ⟨W,g,f,hr,_,hm,hi,r,hg,ho⟩ := witness hs' hc (fun hu => hn ((corollary_1_15 S).mpr hu))
  rw [← saturate_range] at hi ho
  have hd : saturate (imagePaths g.colorful f) ≠ saturate (imagePaths g.gray f) := by
    intro e
    apply ho
    apply Full.sub_sat hi
    rw [e]
    exact .inl hg
  have hne : saturate (range g.colorful) ≠ saturate (range g.gray) := by
    intro e; exact hd (by rw [map_both,map_both,e])
  have h := g.ordered_surface
  have h' := g.cells.recover h
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    ⟨_,_,h'.2⟩ hne hr hm f hd).1 (.choose .refl hi)

end UniqueShortestPaths.Twist
end

noncomputable section
namespace UniqueShortestPaths.Directions
open Set Surface Twist
universe u v
variable {V : Type v} {I : Type u} {P Q : I → Path V}

/-- Use one index per undirected word when assessing a direction
conflict. With repetitions the compatible-choice test is single_test. -/
def Representatives (P : I → Path V) :=
  ∀ i j, P i = P j ∨ P i = (P j).reverse → i = j

theorem no_clash (one : Representatives P) (h : Choice P Q) : ¬ Clash (range Q) := by
  rintro ⟨p,⟨i,rfl⟩,⟨j,hj⟩,hne⟩
  have he : i = j := by
    apply one
    rcases h i with hi|hi <;> rcases h j with hk|hk <;> rw [hk,hi] at hj
    · exact .inr (by simp [hj])
    · exact .inl (by simpa using congrArg Path.reverse hj.symm)
    · exact .inl (by simpa using hj.symm)
    exact .inr (by simpa using hj.symm)
  subst j
  exact hne hj

variable [Fintype I] [Fintype V]

/-- Exact direction-conflict criterion. It suffices to test the
simultaneously restricted sources of the p. 4 remark. -/
theorem conflict_test (hs : ∀ i, (P i).Simple) (hc : Consistent (both P))
    (one : Representatives P) :
    AllStrong P ↔ ∀ (J U E X : Type (max u v)) [TopologicalSpace X] (A B : J → Path U)
      (d : Decomposition J U E X), d.Directed A B → RegularFaces A B →
      ¬ Smaller.{max u v,max u v} (range A) → ∀ f : U → V,
      imagePaths A f ≠ imagePaths B f → imagePaths A f ⊆ saturate (range P) →
      Clash (imagePaths A f) := by
  constructor
  · exact fun ha _ _ _ _ _ _ _ d ho _ _ => forced ha d ho
  intro ht Q hq
  by_contra hn
  obtain ⟨hs',hc'⟩ := directional hs hc hq
  obtain ⟨W,g,f,hr,hm,_,hi,r,hg,ho⟩ := witness hs' hc' hn
  have hd : imagePaths g.colorful f ≠ imagePaths g.gray f := fun e => ho (hi (e.symm ▸ hg))
  have hy : range Q ⊆ saturate (range P) := by
    rintro _ ⟨i,rfl⟩
    rcases hq i with e|e
    · exact .inl ⟨i,e.symm⟩
    exact .inr ⟨i,by simp [e]⟩
  have h := g.ordered_surface
  obtain ⟨p,hp,hq',hne⟩ := ht g.Faces g.Vertices (Dart g.P) g.Space _ _
    (g.cells.asDecomposition h.1) (g.cells.recover h) hr hm f hd (hi.trans hy)
  exact no_clash one hq ⟨p,hi hp,hi hq',hne⟩

end UniqueShortestPaths.Directions
