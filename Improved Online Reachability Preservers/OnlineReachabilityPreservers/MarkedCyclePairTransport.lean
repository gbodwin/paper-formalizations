import OnlineReachabilityPreservers.MarkedCyclePairCleaning

/-! Transport root-incident cycle marks across degree copying while
retaining the marked edges during cycle shortening. -/

namespace OnlineReachabilityPreservers
open SimpleGraph

/-- A marked pair of cycles stays marked under an injective homomorphism. -/
theorem RootedCycleEdgePair.map_of_injective_hom {A B : Type*}
    {G : SimpleGraph A} {H : SimpleGraph B} {L : ℕ} {a : A} {e g : Sym2 A}
    (pair : RootedCycleEdgePair G L a e g) (f : G →g H) (inj : Function.Injective f) :
    RootedCycleEdgePair H L (f a) (Sym2.map f e) (Sym2.map f g) := by
  obtain ⟨x,y,xc,yc,apart,size,he,hg⟩ := pair
  refine ⟨x.map f,y.map f,xc.map inj,yc.map inj,?_,by simpa only [Walk.length_map] using size,
    ?_,?_⟩
  · rw [Set.disjoint_left]
    intro h hx hy
    change h ∈ (x.map f).edges at hx
    change h ∈ (y.map f).edges at hy
    rw [Walk.edges_map] at hx hy
    obtain ⟨u,hu,eqX⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,eqY⟩ := List.mem_map.mp hy
    exact (Set.disjoint_left.mp apart) hu ((Sym2.map.injective inj (eqX.trans eqY.symm)).symm ▸ hv)
  · rw [Walk.edges_map]
    exact List.mem_map_of_mem he
  · rw [Walk.edges_map]
    exact List.mem_map_of_mem hg


private theorem cycle_starts_with_incident_edge {A : Type*} {G : SimpleGraph A} {a b : A}
    {w : G.Walk a a} (cycle : w.IsCycle) (on : s(a,b) ∈ w.edges) :
    ∃ y : G.Walk a a, y.IsCycle ∧ y.edges.head? = some s(a,b) ∧ y.edgeSet = w.edgeSet ∧
      y.length = w.length := by
  obtain ⟨i,hi,mark⟩ := List.mem_iff_getElem.mp on
  have h := hi
  rw [w.length_edges] at h
  have endpoints := mark
  rw [Walk.getElem_edges] at endpoints
  have root := Sym2.eq_iff.mp endpoints
  rcases root with ⟨first,_⟩ | ⟨_,last⟩
  · have iZero : i = 0 := ((cycle.getVert_endpoint_iff h.le).mp first).resolve_right h.ne
    subst i
    refine ⟨w,cycle,?_,rfl,rfl⟩
    rw [List.head?_eq_getElem?, getElem?_pos w.edges 0 hi, mark]
  · have iLast : i+1 = w.length := ((cycle.getVert_endpoint_iff h).mp last).resolve_left (by omega)
    have revIndex : 0+i+1 = w.edges.length := by rw [w.length_edges]; omega
    refine ⟨w.reverse,cycle.reverse,?_,by simp, by simp⟩
    rw [List.head?_eq_getElem?, Walk.edges_reverse, List.getElem?_reverse' revIndex,
      getElem?_pos w.edges i hi, mark]


private theorem marked_cycle_image {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    {a b : A} {w : G.Walk a a} (cycle : w.IsCycle) (mark : s(a,b) ∈ w.edges)
    (f : G →g H) (edgeInj : Set.InjOn (Sym2.map f) G.edgeSet) :
    ∃ t : H.Walk (f a) (f a), t.IsCycle ∧ t.length ≤ w.length ∧
      t.edgeSet ⊆ (Sym2.map f) '' w.edgeSet ∧ s(f a,f b) ∈ t.edges := by
  classical
  obtain ⟨y,yCycle,yMark,ySupport,yLength⟩ := cycle_starts_with_incident_edge cycle mark
  let image := y.map f
  have imageTrail : image.IsTrail := by
    rw [Walk.isTrail_def]
    change (y.map f).edges.Nodup
    rw [Walk.edges_map]
    exact List.Nodup.map_on (fun _ e _ g same =>
      edgeInj (y.edges_subset_edgeSet e) (y.edges_subset_edgeSet g) same) yCycle.isTrail.edges_nodup
  have first : image.edges.head? = some s(f a,f b) := by
    change (y.map f).edges.head? = _
    rw [Walk.edges_map, List.head?_map, yMark, Option.map_some]
    rfl
  have notNil : image ≠ .nil := by
    intro eq
    simp [eq] at first
  have bypassFirst : image.cycleBypass.edges.head? = image.edges.head? := by
    generalize hx : image = u
    cases u <;> simp [Walk.cycleBypass]
  refine ⟨image.cycleBypass, imageTrail.isCycle_cycleBypass notNil,
    image.length_cycleBypass_le_length.trans ?_, ?_, List.mem_of_head? (bypassFirst.trans first)⟩
  · change (y.map f).length ≤ w.length
    rw [Walk.length_map,yLength]
  · intro e he
    have hm := image.edges_cycleBypass_subset_edges he
    change e ∈ (y.map f).edges at hm
    rw [Walk.edges_map] at hm
    obtain ⟨g,inside,equal⟩ := List.mem_map.mp hm
    exact ⟨g, (ySupport ▸ inside), equal⟩

/-- Edge-injective projection may shorten the two cycles. If their
marks are incident to the root, the shortened cycles retain them. -/
theorem RootedCycleEdgePair.map_incident_of_edge_injective_hom {A B : Type*}
    {G : SimpleGraph A} {H : SimpleGraph B} {L : ℕ} {a b c : A}
    (pair : RootedCycleEdgePair G L a s(a,b) s(a,c))
    (f : G →g H) (edgeInj : Set.InjOn (Sym2.map f) G.edgeSet) :
    RootedCycleEdgePair H L (f a) s(f a,f b) s(f a,f c) := by
  obtain ⟨x,y,xc,yc,apart,length,xe,ye⟩ := pair
  obtain ⟨t,tc,tLen,tSupp,tMark⟩ := marked_cycle_image xc xe f edgeInj
  obtain ⟨u,uc,uLen,uSupp,uMark⟩ := marked_cycle_image yc ye f edgeInj
  refine ⟨t,u,tc,uc,?_,(Nat.add_le_add tLen uLen).trans length,tMark,uMark⟩
  rw [Set.disjoint_left]
  intro e he hg
  obtain ⟨v,hv,ev⟩ := tSupp he
  obtain ⟨w,hw,ew⟩ := uSupp hg
  have eq := edgeInj (x.edges_subset_edgeSet hv) (y.edges_subset_edgeSet hw) (ev.trans ew.symm)
  exact (Set.disjoint_left.mp apart) hv (eq.symm ▸ hw)


/-- After degree copying, the row pieces can test their marked edges
in the original graph. The tested occurrences belong to actual pieces
of the copied rows. -/
theorem markedRowSplitSafe_of_original_after_degree_copy
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    {paths : I → List V} {k : ℕ} (simple : ∀ i, (paths i).Nodup) (D L : ℕ)
    (together : let copies := splitListVertices paths D
      ∀ (i j : ListBlockIndex copies L) {x y : ListVertexBlockIndex paths D},
        i.fst = j.fst → x ∈ splitListPaths copies L i → y ∈ splitListPaths copies L j →
        RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inl i.fst)
          s(Sum.inl i.fst,Sum.inr x.fst) s(Sum.inl j.fst,Sum.inr y.fst) → i = j) :
    MarkedRowSplitSafe (splitListVertices paths D) k L := by
  let copies := splitListVertices paths D
  let project : ListVertexBlockIndex paths D → V := Sigma.fst
  have members {i x} (on : x ∈ copies i) : project x ∈ paths i := by
    rw [← splitListVertices_project paths D i]
    exact List.mem_map_of_mem on
  let hom : pathIncidenceGraph copies →g pathIncidenceGraph paths :=
    pathIncidenceGraph_hom id project (fun {_ _} => members)
  have injective : Set.InjOn (Sym2.map hom) (pathIncidenceGraph copies).edgeSet := by
    refine pathIncidenceGraph_hom_edge_injective id project (fun {_ _} => members) ?_
    intro i j x y one two row vertex
    change i = j at row
    subst j
    have mapped : ((copies i).map project).Nodup :=
      (splitListVertices_project paths D i).symm ▸ simple i
    exact ⟨rfl,List.inj_on_of_nodup_map mapped one two vertex⟩
  intro i j x y row one two pair
  refine together i j row one two ?_
  rw [← row] at pair ⊢
  exact pair.map_incident_of_edge_injective_hom hom injective

end OnlineReachabilityPreservers
