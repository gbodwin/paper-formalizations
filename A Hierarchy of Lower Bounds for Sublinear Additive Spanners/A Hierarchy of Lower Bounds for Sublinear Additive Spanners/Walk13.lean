import Independent13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

/-- Pay for the original walk, measuring progress between centers. Both
ends can be off-center. Each strict center pair uses thresholds up to +4γ. -/
theorem ticket (hx : Access (subgraph G E) A γ x) (hy : Access (subgraph G E) A γ y)
    (w : Shortest G x y n) (far : ¬Access G B (n+3*γ) x)
    (bad : ¬Near (subgraph G E) x y (n+6*γ))
    (h : E ⊆ D) (hi : i ≤ n) (a : Access (subgraph G E) A γ z)
    (l : Near (subgraph G D) x z i) (r : Near (subgraph G D) z y (n-i)) :
    ∃ t ∈ score G A B (2*γ) D \ score G A B (2*γ) E,
      if t.1 then t.2.2 = i+2*γ else t.2.2 = n-i+2*γ := by
  obtain ⟨u,hu,p⟩ := hx
  obtain ⟨v,hv,q⟩ := hy
  obtain ⟨c,hc,s⟩ := a
  have xg := p.lift (mono (G := G) h)
  have yg := q.lift (mono (G := G) h)
  have zg := s.lift (mono (G := G) h)
  have left : Near (subgraph G D) u c (i+2*γ) :=
    ((xg.flip.trans l).trans zg).weaken (by omega)
  have right : Near (subgraph G D) c v (n-i+2*γ) :=
    ((zg.flip.trans r).trans yg).weaken (by omega)
  have gl : Near G x c (i+γ) := (l.trans zg).lift (fun _ _ e => e.1)
  have gr : Near G c y (γ+(n-i)) := (zg.flip.trans r).lift (fun _ _ e => e.1)
  have xp : Near G x u γ := p.lift (fun _ _ e => e.1)
  have yp : Near G y v γ := q.lift (fun _ _ e => e.1)
  by_cases b : Near (subgraph G E) u c (i+2*γ)
  · have hn : ¬Access G B (n-i+2*γ) c := by
      rintro ⟨t,g,e⟩
      exact far ⟨_,g,(gl.trans e).weaken (by omega)⟩
    have no : ¬Near (subgraph G E) c v (n-i+2*γ) :=
      fun e => bad (((p.trans b).trans (e.trans q.flip)).weaken (by omega))
    refine ⟨(false,(c,v),n-i+2*γ),gain false hc hv hn right no ?_,rfl⟩
    intro m hm
    have z' : Near G c v m := ⟨_,hm.1,le_rfl⟩
    have := shortest_le w ((gl.trans z').trans yp.flip)
    omega
  · have hn : ¬Access G B (i+2*γ) u := by
      rintro ⟨t,g,e⟩
      exact far ⟨_,g,(xp.trans e).weaken (by omega)⟩
    refine ⟨(true,(u,c),i+2*γ),gain true hu hc hn left b ?_,rfl⟩
    intro m hm
    have z' : Near G u c m := ⟨_,hm.1,le_rfl⟩
    have := shortest_le w ((xp.trans z').trans gr)
    omega

theorem extend (base : Local G (subgraph G E) A 1 0 γ)
    (hx : Access (subgraph G E) A γ x) (hy : Access (subgraph G E) A γ y) (w : Shortest G x y n)
    (far : ¬Access G B (n+3*γ) x) (bad : ¬Near (subgraph G E) x y (n+6*γ)) :
    ∃ D : Edges V, E ⊆ D ∧ E.card < D.card ∧
      D.card + (score G A B (2*γ) E).card ≤ E.card + (score G A B (2*γ) D).card := by
  obtain ⟨f,rfl,rfl,line⟩ := line w.1
  let missing := (Finset.range n).filter fun i => ¬arc E (f i) (f (i+1))
  let D := E ∪ missing.image (fun i => (f i,f (i+1)))
  have hd : E ⊆ D := Finset.subset_union_left
  have p : ∀ i, i < n → (subgraph G D).adj (f i) (f (i+1)) := by
    intro i hi
    refine ⟨line i hi,?_⟩
    by_cases h : arc E (f i) (f (i+1))
    · exact (mono hd _ _ (show (subgraph G E).adj _ _ from ⟨line i hi,h⟩)).2
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (show i ∈ missing from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)))
  have cost : D.card ≤ E.card + missing.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have strict : E.card < D.card := by
    by_contra! h
    have he := Finset.eq_of_subset_of_card_le hd h
    rw [he] at bad
    exact bad ⟨_, walk_line f p, by omega⟩
  let Δ := score G A B (2*γ) D \ score G A B (2*γ) E
  have witness (i : missing) : ∃ t ∈ Δ,
      if t.1 then t.2.2 = i.val+2*γ else t.2.2 = n-i.val+2*γ := by
    obtain ⟨hi,hni⟩ := Finset.mem_filter.mp i.property
    have hl := Finset.mem_range.mp hi
    have a : Access (subgraph G E) A γ (f i) := by
      rcases base _ _ _ (.step (line _ hl)) le_rfl with ⟨m,wm,hm⟩|⟨g,_⟩
      · obtain ⟨u,hx',hy',hu⟩ := Hierarchy.Upper.line wm
        have hn : m = 1 := by
          by_contra h
          have eq : f i = f (i.val+1) := by rw [← hx',← hy', show m=0 by omega]
          have he := line _ hl
          rw [eq] at he
          exact G.noLoop _ he
        subst m
        have he := hu 0 (by decide)
        rw [hx',hy'] at he
        exact (hni he.2).elim
      · exact g
    exact ticket hx hy w far bad hd hl.le a
      ⟨_,piece f p (Nat.zero_le _) hl.le,by omega⟩
      ⟨_,piece f p hl.le le_rfl,le_rfl⟩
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
  have e := Finset.card_sdiff_add_card_eq_card (score_incl G A B (2*γ) hd)
  exact ⟨D,hd,strict,by unfold Δ at hc; omega⟩

end Walk13
end
