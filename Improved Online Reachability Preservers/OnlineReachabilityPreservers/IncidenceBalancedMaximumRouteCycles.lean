import OnlineReachabilityPreservers.IncidenceBalancedMaximumObstructions
import OnlineReachabilityPreservers.IncidenceForbiddenComparisonWalks

/-! Short cycles through long-row incidences at balanced maxima. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open SimpleGraph

private theorem short_missing_walk_of_conflicting_pair {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} {i : Fin p} {x u : Fin n}
    (free : localOrderAdmissible half k rows) (missing : x ∉ rows i) (uOn : u ∈ rows i)
    (blocked : forbiddenAddedComparison half k rows i x u) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x), w.length+1 ≤ 2*k := by
  have different : x≠u := fun eq => missing (eq.symm ▸ uOn)
  obtain ⟨path,short,_⟩ := forbiddenAddedComparison_exists_short_other_row_walk free different blocked
  have edge : (pathIncidenceGraph rows).Adj (.inl i) (.inr u) := uOn
  refine ⟨SimpleGraph.Walk.cons edge path.reverse,?_⟩
  simpa only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_reverse,Nat.add_assoc] using short

/-- At a minimum-square indexed maximum, short incidence routes from a
shorter row to a missing label survive trimming any much longer row. -/
theorem minimum_rowLengthEnergy_short_walk_after_long_row_trim {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (shortened : List (Fin n))
    (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) :
    let trimmed := Function.update rows j shortened
    ∃ w : (pathIncidenceGraph trimmed).Walk (.inl i) (.inr x), w.length+1 ≤ 2*k := by
  let trimmed := Function.update rows j shortened
  have different : i≠j := by intro eq; subst j; omega
  have same : trimmed i=rows i := Function.update_of_ne different _ _
  have trimSub (r) : (trimmed r).Sublist (rows r) := by
    by_cases equal : r=j
    · subst r
      simpa only [trimmed,Function.update_self] using sub
    · change (Function.update rows j shortened r).Sublist (rows r)
      rw [Function.update_of_ne equal]
  have trimFree := localOrderAdmissible_of_sublist simple trimSub free
  obtain ⟨u,uOn,_,_,blocked,_,_⟩ :=
    minimum_rowLengthEnergy_conflicting_insertions_after_long_row_trim simple free minimal i j gap shortened sub oneLess x missing
  have xMissing : x∉trimmed i := by rwa [same]
  have uIn : u∈trimmed i := by rwa [same]
  exact short_missing_walk_of_conflicting_pair trimFree xMissing uIn blocked

/-- The same short-route robustness holds for distinct nonempty maxima
selected by the squared-length potential through cutoff at least two. -/
theorem literal_minimum_rowLengthEnergy_short_walk_after_long_row_trim {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∑ j, (other j).length) = (∑ j, (rows j).length) →
      rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (shortened : List (Fin n))
    (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) :
    let trimmed := Function.update rows j shortened
    ∃ w : (pathIncidenceGraph trimmed).Walk (.inl i) (.inr x), w.length+1 ≤ 2*k := by
  let trimmed := Function.update rows j shortened
  have different : i≠j := by intro eq; subst j; omega
  have same : trimmed i=rows i := Function.update_of_ne different _ _
  have trimSub (r) : (trimmed r).Sublist (rows r) := by
    by_cases equal : r=j
    · subst r
      simpa only [trimmed,Function.update_self] using sub
    · change (Function.update rows j shortened r).Sublist (rows r)
      rw [Function.update_of_ne equal]
  have trimFree := localOrderAdmissible_of_sublist simple trimSub free
  obtain ⟨u,uOn,_,_,blocked,_,_⟩ :=
    literal_minimum_rowLengthEnergy_conflicting_insertions_after_long_row_trim simple free distinctRows nonempty two minimal
      i j gap shortened sub oneLess x missing
  have xMissing : x∉trimmed i := by rwa [same]
  have uIn : u∈trimmed i := by rwa [same]
  exact short_missing_walk_of_conflicting_pair trimFree xMissing uIn blocked

private theorem walk_map_from_removed_incidence {n p : ℕ} {rows : Fin p → List (Fin n)}
    {i j : Fin p} {x z : Fin n} (simple : (rows j).Nodup)
    (w : (pathIncidenceGraph (Function.update rows j ((rows j).erase z))).Walk (.inl i) (.inr x)) :
    ∃ w' : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w'.length=w.length ∧ s(Sum.inl j,Sum.inr z) ∉ w'.edges := by
  let trimmed := Function.update rows j ((rows j).erase z)
  have subset (r) : ∀ v ∈ trimmed r, v ∈ rows r := by
    by_cases equal : r=j
    · subst r
      rw [show trimmed j=(rows j).erase z from Function.update_self _ _ _]
      exact fun _ on => List.erase_sublist.subset on
    · rw [show trimmed r=rows r from Function.update_of_ne equal _ _]
      exact fun _ => id
  have graph : pathIncidenceGraph trimmed ≤ pathIncidenceGraph rows := by
    rintro (r|u) (s|v) edge
    · exact edge
    · exact subset r v edge
    · exact subset s u edge
    · exact edge
  refine ⟨w.mapLe graph,Walk.length_mapLe _ _,?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  intro edge
  have connected := (SimpleGraph.mem_edgeSet (G := pathIncidenceGraph trimmed)).mp (w.edges_subset_edgeSet edge)
  change z ∈ trimmed j at connected
  rw [show trimmed j=(rows j).erase z from Function.update_self _ _ _] at connected
  exact simple.not_mem_erase connected

private theorem length_erase_add_one {V : Type*} [DecidableEq V] {row : List V} {z : V}
    (present : z∈row) : (row.erase z).length+1=row.length := by
  have length := List.length_erase (l := row) (a := z)
  rw [ite_eq_left present] at length
  have positive := List.length_pos_of_mem present
  omega

/-- In a square-minimal indexed maximum, no incidence at a sufficiently
longer row is required by every short route to a missing label of the
shorter row. -/
theorem minimum_rowLengthEnergy_short_walk_avoiding_long_row_incidence {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (z : Fin n) (present : z∈rows j)
    (x : Fin n) (missing : x∉rows i) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w.length+1≤2*k ∧ s(Sum.inl j,Sum.inr z) ∉ w.edges := by
  have oneLess : ((rows j).erase z).length+1=(rows j).length := length_erase_add_one present
  obtain ⟨path,short⟩ := minimum_rowLengthEnergy_short_walk_after_long_row_trim simple free minimal i j gap
    ((rows j).erase z) List.erase_sublist oneLess x missing
  obtain ⟨w,length,avoids⟩ := walk_map_from_removed_incidence (simple j) path
  exact ⟨w,by rwa [length],avoids⟩

/-- The literal maximum has the same avoid-one-incidence conclusion at
cutoff at least two. -/
theorem literal_minimum_rowLengthEnergy_short_walk_avoiding_long_row_incidence {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∑ j, (other j).length) = (∑ j, (rows j).length) →
      rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (z : Fin n) (present : z∈rows j)
    (x : Fin n) (missing : x∉rows i) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w.length+1≤2*k ∧ s(Sum.inl j,Sum.inr z) ∉ w.edges := by
  have oneLess : ((rows j).erase z).length+1=(rows j).length := length_erase_add_one present
  obtain ⟨path,short⟩ := literal_minimum_rowLengthEnergy_short_walk_after_long_row_trim simple free distinctRows nonempty two minimal
    i j gap ((rows j).erase z) List.erase_sublist oneLess x missing
  obtain ⟨w,length,avoids⟩ := walk_map_from_removed_incidence (simple j) path
  exact ⟨w,by rwa [length],avoids⟩

private theorem trail_edge_on_short_cycle_of_avoiding_walk {V : Type*} {G : SimpleGraph V} {a b u v : V}
    {p q : G.Walk a b} (trail : p.IsTrail) (present : s(u,v) ∈ p.edges) (absent : s(u,v) ∉ q.edges) :
    ∃ c : G.Walk u u, c.IsCycle ∧ s(u,v)∈c.edges ∧ c.length ≤ p.length+q.length := by
  classical
  obtain ⟨i,inside,located⟩ := p.mk_mem_edges_iff_exists.mp present
  let rest := (p.drop (i+1)).append (q.reverse.append (p.take i))
  have avoids : s(u,v) ∉ rest.edges := by
    intro member
    simp only [rest,Walk.edges_append,Walk.edges_drop,Walk.edges_take,Walk.edges_reverse,
      List.mem_append,List.mem_reverse] at member
    have fit : i < p.edges.length := by simpa only [p.length_edges] using inside
    have eq : p.edges[i] = s(u,v) := by rw [Walk.getElem_edges]; exact located
    rcases member with tail | middle | head
    · have marked : s(u,v) ∈ p.edges.take (i+1) := by
        apply List.mem_iff_getElem.mpr
        exact ⟨i,by rw [List.length_take]; omega,by rwa [List.getElem_take]⟩
      exact List.disjoint_take_drop trail.edges_nodup le_rfl marked tail
    · exact absent middle
    · have marked : s(u,v) ∈ p.edges.drop i := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0,by rw [List.length_drop]; omega,by simpa only [List.getElem_drop,Nat.add_zero] using eq⟩
      exact List.disjoint_take_drop trail.edges_nodup le_rfl head marked
  have length : rest.length+1=p.length+q.length := by
    simp only [rest,Walk.length_append,Walk.drop_length,Walk.take_length,Walk.length_reverse,min_eq_left inside.le]
    omega
  have path : ∃ w : G.Walk v u, s(u,v) ∉ w.edges ∧ w.length+1=p.length+q.length := by
    rcases Sym2.eq_iff.mp located with ⟨atU,atV⟩ | ⟨atV,atU⟩
    · exact ⟨rest.copy atV atU,by simpa only [Walk.edges_copy] using avoids,
        by simpa only [Walk.length_copy] using length⟩
    · exact ⟨rest.reverse.copy atV atU,by simpa only [Walk.edges_copy,Walk.edges_reverse,List.mem_reverse] using avoids,
        by simpa only [Walk.length_copy,Walk.length_reverse] using length⟩
  obtain ⟨w,safe,len⟩ := path
  have edge : G.Adj u v := (SimpleGraph.mem_edgeSet (G := G)).mp (p.edges_subset_edgeSet present)
  let cycle := SimpleGraph.Walk.cons edge w.bypass
  have cyclic : cycle.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff w.bypass edge).mpr
    ⟨w.bypass_isPath,fun on => safe (w.edges_bypass_subset_edges on)⟩
  have on : s(u,v) ∈ cycle.edges := by simp [cycle]
  exact ⟨cycle,cyclic,on,(Nat.add_le_add_right w.length_bypass_le_length 1).trans_eq len⟩

/-- If a short trail from the receiver to a missing label uses an
incidence of a sufficiently longer row, that incidence lies on an
original cycle of length at most `4*k-2`. -/
theorem minimum_rowLengthEnergy_long_row_edge_of_short_trail_on_cycle {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (z : Fin n) (present : z∈rows j)
    (x : Fin n) (missing : x∉rows i) {p : (pathIncidenceGraph rows).Walk (.inl i) (.inr x)}
    (trail : p.IsTrail) (short : p.length+1≤2*k) (uses : s(Sum.inl j,Sum.inr z) ∈ p.edges) :
    ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
      c.IsCycle ∧ s(Sum.inl j,Sum.inr z) ∈ c.edges ∧ c.length+2≤4*k := by
  obtain ⟨q,qShort,avoids⟩ :=
    minimum_rowLengthEnergy_short_walk_avoiding_long_row_incidence simple free minimal i j gap z present x missing
  obtain ⟨c,cyclic,on,length⟩ := trail_edge_on_short_cycle_of_avoiding_walk trail uses avoids
  exact ⟨c,cyclic,on,by omega⟩

private theorem all_short_routes_avoiding_donor_incidence {n p k : ℕ} {rows : Fin p → List (Fin n)}
    {i j : Fin p} (different : i≠j) (positive : 0<k) (z : Fin n)
    (missingRoute : ∀ x, x∉rows i → ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w.length+1≤2*k ∧ s(Sum.inl j,Sum.inr z)∉w.edges) :
    ∀ x, ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w.length+1≤2*k ∧ s(Sum.inl j,Sum.inr z)∉w.edges := by
  intro x
  by_cases on : x∈rows i
  · have edge : (pathIncidenceGraph rows).Adj (.inl i) (.inr x) := on
    refine ⟨SimpleGraph.Walk.cons edge SimpleGraph.Walk.nil,by simp; omega,?_⟩
    intro equal
    simp only [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_singleton] at equal
    rcases Sym2.eq_iff.mp equal with ⟨same,_⟩ | ⟨impossible,_⟩
    · exact different (Sum.inl.inj same.symm)
    · cases impossible
  · exact missingRoute x on

private theorem donor_incidence_cycle_of_avoiding_routes {n p k : ℕ} {rows : Fin p → List (Fin n)}
    (simple : ∀ j, (rows j).Nodup) (i j : Fin p) (z : Fin n) (present : z∈rows j) (long : 2≤(rows j).length)
    (route : ∀ x : Fin n, ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x),
      w.length+1≤2*k ∧ s(Sum.inl j,Sum.inr z)∉w.edges) :
    ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
      c.IsCycle ∧ s(Sum.inl j,Sum.inr z)∈c.edges ∧ c.length≤4*k := by
  let a := (rows j)[0]'(by omega)
  let b := (rows j)[1]'(by omega)
  have different : a≠b := by
    intro same
    have ranks := congrArg (rows j).idxOf same
    simp only [a,b,(simple j).idxOf_getElem] at ranks
    omega
  obtain ⟨y,yOn,apart⟩ : ∃ y∈rows j, y≠z := by
    by_cases eq : a=z
    · exact ⟨b,List.getElem_mem _,fun eb => different (eq.trans eb.symm)⟩
    · exact ⟨a,List.getElem_mem _,eq⟩
  obtain ⟨toY,shortY,noY⟩ := route y
  obtain ⟨toZ,shortZ,noZ⟩ := route z
  have edgeZ : (pathIncidenceGraph rows).Adj (.inl j) (.inr z) := present
  have edgeY : (pathIncidenceGraph rows).Adj (.inl j) (.inr y) := yOn
  let marked := SimpleGraph.Walk.cons edgeZ SimpleGraph.Walk.nil
  let alternate := SimpleGraph.Walk.cons edgeY (toY.reverse.append toZ)
  have avoids : s(Sum.inl j,Sum.inr z) ∉ alternate.edges := by
    intro mem
    simp only [alternate,SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_reverse,
      List.mem_cons,List.mem_append,List.mem_reverse] at mem
    rcases mem with same | yWalk | zWalk
    · rcases Sym2.eq_iff.mp same with ⟨_,labels⟩ | ⟨impossible,_⟩
      · exact apart (Sum.inr.inj labels.symm)
      · cases impossible
    · exact noY yWalk
    · exact noZ zWalk
  have size : marked.length+alternate.length≤4*k := by
    simp only [marked,alternate,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse]
    omega
  have presentEdge : s(Sum.inl j,Sum.inr z) ∈ marked.edges := by simp [marked]
  obtain ⟨c,cycle,on,length⟩ := trail_edge_on_short_cycle_of_avoiding_walk (q := alternate)
    (p := marked) (by simp [marked,SimpleGraph.Walk.isTrail_def]) presentEdge avoids
  exact ⟨c,cycle,on,length.trans size⟩

/-- In a square-minimal indexed maximum, if a row is at least two longer
than some other row, each of its incidences lies on an original cycle of
length at most four times the positive cutoff. -/
theorem minimum_rowLengthEnergy_long_row_incidence_on_cycle {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (positive : 0<k) (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (z : Fin n) (present : z∈rows j) :
    ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j), c.IsCycle ∧
      s(Sum.inl j,Sum.inr z) ∈ c.edges ∧ c.length≤4*k := by
  have different : i≠j := by intro eq; subst j; omega
  apply donor_incidence_cycle_of_avoiding_routes simple i j z present (by omega)
  exact all_short_routes_avoiding_donor_incidence different positive z
    (minimum_rowLengthEnergy_short_walk_avoiding_long_row_incidence simple free minimal i j gap z present)

/-- The same incidence-cycle conclusion holds for a square-minimal
distinct nonempty maximum through cutoff at least two. -/
theorem literal_minimum_rowLengthEnergy_long_row_incidence_on_cycle {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∑ j, (other j).length) = (∑ j, (rows j).length) →
      rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (z : Fin n) (present : z∈rows j) :
    ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j), c.IsCycle ∧
      s(Sum.inl j,Sum.inr z) ∈ c.edges ∧ c.length≤4*k := by
  have different : i≠j := by intro eq; subst j; omega
  apply donor_incidence_cycle_of_avoiding_routes simple i j z present (by omega)
  exact all_short_routes_avoiding_donor_incidence different (by omega) z
    (literal_minimum_rowLengthEnergy_short_walk_avoiding_long_row_incidence simple free distinctRows nonempty two minimal
      i j gap z present)

end OnlineReachabilityPreservers
