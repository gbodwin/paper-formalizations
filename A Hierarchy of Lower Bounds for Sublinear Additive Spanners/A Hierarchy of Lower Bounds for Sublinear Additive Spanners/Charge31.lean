import Prefix31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Zero31
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Finset V} {x y z : V} {n i : ℕ}

/-- The successor of each missing edge supplies a witness. Its predecessor
on the path excludes promotions up to the exact radius needed on the right. -/
theorem internal (hx : x ∈ A) (hy : y ∈ A) (w : Shortest G x y n)
    (far : ¬Access G B n x) (bad : ¬Near (subgraph G E) x y (n+2))
    (h : E ⊆ D) (hi : i < n)
    (a : ∃ c ∈ A, (subgraph G E).adj z c ∧ ¬Access G B (n-i+1) c)
    (l : Near (subgraph G D) x z i) (r : Near (subgraph G D) z y (n-i)) :
    ∃ t ∈ score G A B 1 D \ score G A B 1 E,
      if t.1 then t.2.2 = i+1 else t.2.2 = n-i+1 := by
  obtain ⟨v,hv,p,remote⟩ := a
  have pn := (AdjNear p).lift (Upper.mono h)
  have left := l.trans pn
  have right := pn.flip.trans r
  have gl : Near G x v (i+1) := left.lift (fun _ _ e => e.1)
  have gr : Near G v y (n-i+1) :=
    (right.lift (fun _ _ e => e.1)).weaken (by omega)
  by_cases b : Near (subgraph G E) x v (i+1)
  · have no : ¬Near (subgraph G E) v y (n-i+1) :=
      fun e => bad ((b.trans e).weaken (by omega))
    refine ⟨(false,(v,y),n-i+1),gain false hv hy remote (right.weaken (by omega)) no ?_,rfl⟩
    intro m hm
    have := shortest_le w (gl.trans (show Near G v y m from ⟨_,hm.1,le_rfl⟩))
    omega
  · have hn : ¬Access G B (i+1) x := fun e => far (e.more hi)
    refine ⟨(true,(x,v),i+1),gain true hx hv hn left b ?_,rfl⟩
    intro m hm
    have := shortest_le w ((show Near G x v m from ⟨_,hm.1,le_rfl⟩).trans gr)
    omega

/-- Reserve threshold n+1 for the final edge. Eligibility uses n itself. -/
theorem last {A B : Set V} (hx : x ∈ A) (hy : y ∈ A) (w : Shortest G x y n)
    (far : ¬Access G B n x) (bad : ¬Near (subgraph G E) x y (n+2))
    (l : Near (subgraph G D) x y n) :
    (true,(x,y),n+1) ∈ score G A B 1 D \ score G A B 1 E := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨?_,l.weaken (by simp)⟩,
    fun e => bad ((Finset.mem_filter.mp e).2.weaken (by simp))⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨(x,y),?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy,n,⟨_,w.1,le_rfl⟩,far⟩
  · exact Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by decide),
      Prod.ext rfl (by simp [(shortest_iff.mp w).2])⟩

theorem augment (base : Guard G A B E)
    (hx : x ∈ A) (hy : y ∈ A) (w : Shortest G x y n)
    (far : ¬Access G B n x) (bad : ¬Near (subgraph G E) x y (n+2*1)) :
    ∃ D : Edges V, E ⊆ D ∧ E.card < D.card ∧
      D.card + (score G A B 1 E).card ≤ E.card + (score G A B 1 D).card := by
  obtain ⟨f,rfl,rfl,line⟩ := line w.1
  let missing := (Finset.range n).filter fun i => ¬arc E (f i) (f (i+1))
  let D := E ∪ missing.image (fun i => (f i,f (i+1)))
  have hd : E ⊆ D := Finset.subset_union_left
  have p : ∀ i, i < n → (subgraph G D).adj (f i) (f (i+1)) := by
    intro i hi
    refine ⟨line i hi,?_⟩
    by_cases h : arc E (f i) (f (i+1))
    · exact (Upper.mono hd _ _ (show (subgraph G E).adj _ _ from ⟨line i hi,h⟩)).2
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (show i ∈ missing from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)))
  have cost : D.card ≤ E.card + missing.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have strict : E.card < D.card := by
    by_contra! h
    have he := Finset.eq_of_subset_of_card_le hd h
    rw [he] at bad
    exact bad ⟨_, walk_line f p, by omega⟩
  let Δ := score G A B 1 D \ score G A B 1 E
  have witness (i : missing) : ∃ t ∈ Δ,
      if t.1 then t.2.2 = i.val+2 else t.2.2 = n-i.val := by
    obtain ⟨hi,hni⟩ := Finset.mem_filter.mp i.property
    have hl := Finset.mem_range.mp hi
    by_cases he : i.val+1 = n
    · have g : Near (subgraph G D) (f 0) (f n) n := ⟨_,walk_line f p,le_rfl⟩
      exact ⟨_,last hx hy w far bad g,by simp [← he]⟩
    have remote : ¬ Access G B (n-(i.val+1)+1) (f i) := by
      rintro ⟨u,hu,v⟩
      have l : Near G (f 0) (f i) i.val := ⟨_,piece f line (Nat.zero_le _) hl.le,by omega⟩
      exact far ⟨_,hu,(l.trans v).weaken (by omega)⟩
    have a := base _ _ (G.symm (line _ hl)) (fun e => hni e.symm) _ remote
    obtain ⟨t,d,ht⟩ := internal hx hy w far bad hd (by omega : i.val+1 < n) a
      ⟨_,piece f p (Nat.zero_le _) hl,by omega⟩
      ⟨_,piece f p hl le_rfl,le_rfl⟩
    exact ⟨t,d,by split at ht <;> split <;> first | contradiction | omega⟩
  choose g hm hg using witness
  have inj : Function.Injective (fun i : missing => (⟨g i,hm i⟩ : Δ)) := by
    intro i j h
    have he : g i = g j := congrArg Subtype.val h
    have a := hg i
    have b := hg j
    rw [he] at a
    have := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
    apply Subtype.ext
    split at a <;> split at b <;> first | contradiction | omega
  have hc : missing.card ≤ Δ.card := by simpa using Fintype.card_le_of_injective _ inj
  have e := Finset.card_sdiff_add_card_eq_card (score_incl G A B 1 hd)
  exact ⟨D,hd,strict,by unfold Δ at hc; omega⟩

end Zero31
end
