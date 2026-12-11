import OnlineReachabilityPreservers.MarkedCyclePairCleaning

/-! Missing-incidence saturation at exact bridge-free maxima. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open SimpleGraph Finset

private theorem closed_trail_walk_avoiding_edge {V : Type*} {G : SimpleGraph V} {a u v : V}
    {walk : G.Walk a a} (trail : walk.IsTrail) (edge : s(u,v) ∈ walk.edges) :
    ∃ rest : (G.deleteEdges {s(u,v)}).Walk u v, rest.length + 1 = walk.length := by
  classical
  obtain ⟨i,inside,located⟩ := walk.mk_mem_edges_iff_exists.mp edge
  let rest := (walk.drop (i+1)).append (walk.take i)
  have noEdge : ∀ e, e ∈ rest.edges → e ∉ ({s(u,v)} : Set (Sym2 V)) := by
    intro e present bad
    rw [Set.mem_singleton_iff] at bad
    subst e
    simp only [rest,Walk.edges_append,Walk.edges_drop,Walk.edges_take,List.mem_append] at present
    have vLen : i < walk.edges.length := by simpa only [walk.length_edges] using inside
    have eq : walk.edges[i] = s(u,v) := by rw [Walk.getElem_edges]; exact located
    rcases present with late | early
    · have mid : s(u,v) ∈ (walk.edges.take (i+1)) := by
        apply List.mem_iff_getElem.mpr
        exact ⟨i, by rw [List.length_take]; omega, by rwa [List.getElem_take]⟩
      exact List.disjoint_take_drop trail.edges_nodup le_rfl mid late
    · have mid : s(u,v) ∈ (walk.edges.drop i) := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by rw [List.length_drop]; omega, by simpa only [List.getElem_drop,Nat.add_zero] using eq⟩
      exact List.disjoint_take_drop trail.edges_nodup le_rfl early mid
  have length : (rest.toDeleteEdges {s(u,v)} noEdge).length + 1 = walk.length := by
    change (rest.transfer _ _).length + 1 = walk.length
    rw [Walk.length_transfer]
    simp only [rest,Walk.length_append,Walk.drop_length,Walk.take_length,min_eq_left inside.le]
    omega
  obtain ⟨headEq, tailEq⟩ | ⟨headEq, tailEq⟩ := Sym2.eq_iff.mp located
  · exact ⟨(rest.toDeleteEdges _ noEdge).reverse.copy headEq tailEq, by simp only [Walk.length_copy,Walk.length_reverse]; exact length⟩
  · exact ⟨(rest.toDeleteEdges _ noEdge).copy tailEq headEq, by simp only [Walk.length_copy]; exact length⟩

/-- Append a vertex at one row, keeping every other row unchanged. -/
def appendIncidence {I V : Type*} [DecidableEq I] (rows : I → List V) (i : I) (x : V) : I → List V :=
  Function.update rows i (rows i ++ [x])

private theorem mem_before_appendIncidence {I V : Type*} [DecidableEq I] {rows : I → List V}
    {i r : I} {x v : V} (member : v ∈ appendIncidence rows i x r)
    (outside : s(Sum.inl r,Sum.inr v) ≠ s(Sum.inl i,Sum.inr x)) : v ∈ rows r := by
  by_cases eq : r = i
  · subst r
    have vx : v ≠ x := fun h => outside (by rw [h])
    simpa [appendIncidence,List.mem_append,vx] using member
  · simpa [appendIncidence,Function.update_of_ne eq] using member

private theorem delete_appended_incidence_le {I V : Type*} [DecidableEq I]
    (rows : I → List V) (i : I) (x : V) :
    (pathIncidenceGraph (appendIncidence rows i x)).deleteEdges {s(Sum.inl i,Sum.inr x)} ≤
      pathIncidenceGraph rows := by
  intro a b adjacent
  have edge := SimpleGraph.deleteEdges_adj.mp adjacent
  cases a with
  | inl r =>
    cases b with
    | inl r' => exact edge.1
    | inr v => exact mem_before_appendIncidence edge.1 (by simpa using edge.2)
  | inr v =>
    cases b with
    | inl r => exact mem_before_appendIncidence edge.1 (by simpa only [Set.mem_singleton_iff,Sym2.eq_swap] using edge.2)
    | inr v' => exact edge.1

private theorem bridge_before_appendIncidence_or_short_walk {I V : Type*} [DecidableEq I] [DecidableEq V]
    {rows : I → List V} {i : I} {x : V} {d : ℕ}
    (b : Bridge (SourceAudit.BeforeIn (appendIncidence rows i x)) d) :
    (∃ old : Bridge (SourceAudit.BeforeIn rows) d, old.arc = b.arc ∧ old.river = b.river) ∨
      (∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x), w.length + 1 = 2*(d+2)) := by
  classical
  obtain ⟨cycle,cyclic,length,arcs,riverFirst,riverLast⟩ := b.exists_incidence_cycle_with_steps
  by_cases added : s(Sum.inl i,Sum.inr x) ∈ cycle.edges
  · obtain ⟨rest,short⟩ := closed_trail_walk_avoiding_edge cyclic.isTrail added
    exact Or.inr ⟨rest.mapLe (delete_appended_incidence_le rows i x),by simpa only [Walk.length_mapLe,length] using short⟩
  have oldStep {r a c} (step : SourceAudit.BeforeIn (appendIncidence rows i x) r a c)
      (ea : s(Sum.inl r,Sum.inr a) ∈ cycle.edges) (ec : s(Sum.inl r,Sum.inr c) ∈ cycle.edges) :
      SourceAudit.BeforeIn rows r a c := by
    have am := mem_before_appendIncidence step.1 (fun eq => added (eq ▸ ea))
    have cm := mem_before_appendIncidence step.2.1 (fun eq => added (eq ▸ ec))
    by_cases eq : r = i
    · subst r
      refine ⟨am,cm,?_⟩
      have earlier := step.2.2
      change (appendIncidence rows i x i).idxOf a < (appendIncidence rows i x i).idxOf c at earlier
      simpa only [appendIncidence,Function.update_self,List.idxOf_append_of_mem am,List.idxOf_append_of_mem cm] using earlier
    · simpa only [SourceAudit.BeforeIn,appendIncidence,Function.update_of_ne eq] using step
  exact Or.inl ⟨{
    vertex := b.vertex
    arc := b.arc
    river := b.river
    distinctVertices := b.distinctVertices
    distinctArcs := b.distinctArcs
    river_ne_arc := b.river_ne_arc
    riverStep := oldStep b.riverStep riverFirst riverLast
    arcStep := fun a => oldStep (b.arcStep a) (arcs a).1 (arcs a).2 },rfl,rfl⟩

/-- A new incidence cannot introduce a bridge through cutoff `k` unless
its endpoints were already joined by a walk of length at most `2k-1`. -/
theorem localOrderAdmissible_appendIncidence {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} (i : I) (x : V)
    (free : localOrderAdmissible half k rows)
    (far : ∀ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x), 2*k < w.length+1) :
    localOrderAdmissible half k (appendIncidence rows i x) := by
  have project {d : ℕ} (fits : d+2 ≤ k)
      (b : Bridge (SourceAudit.BeforeIn (appendIncidence rows i x)) d) :
      ∃ old : Bridge (SourceAudit.BeforeIn rows) d, old.arc = b.arc ∧ old.river = b.river := by
    rcases bridge_before_appendIncidence_or_short_walk b with old | ⟨w,short⟩
    · exact old
    · exact ((far w).not_ge (short.trans_le (Nat.mul_le_mul_left 2 fits))).elim
  cases half
  · intro d fits
    refine ⟨fun b => ?_⟩
    obtain ⟨old,_,_⟩ := project fits b
    exact (free fits).false old
  · intro d fits b earlier
    obtain ⟨old,arc,river⟩ := project fits b
    exact free fits old (by rwa [arc,river])

/-- Increasing the length in one row by one increases total mass by one. -/
theorem sum_row_lengths_of_single_increment {I V : Type*} [Fintype I] [DecidableEq I]
    {rows updated : I → List V} (i : I) (same : ∀ j, j ≠ i → updated j = rows j)
    (added : (updated i).length = (rows i).length+1) :
    ∑ j, (updated j).length = (∑ j, (rows j).length)+1 := by
  have before := Finset.sum_erase_add Finset.univ (fun j => (rows j).length) (Finset.mem_univ i)
  have after := Finset.sum_erase_add Finset.univ (fun j => (updated j).length) (Finset.mem_univ i)
  have unchanged : ∑ j ∈ Finset.univ.erase i, (updated j).length =
      ∑ j ∈ Finset.univ.erase i, (rows j).length := by
    apply Finset.sum_congr rfl
    intro j on
    rw [same j (Finset.mem_erase.mp on).1]
  rw [unchanged,added] at after
  omega

private theorem appendIncidence_balance {n p : ℕ} (rows : Fin p → List (Fin n))
    (i : Fin p) (x : Fin n) :
    ∑ r, (appendIncidence rows i x r).length = (∑ r, (rows r).length)+1 :=
  sum_row_lengths_of_single_increment i (fun r h => Function.update_of_ne h _ _) (by simp [appendIncidence])

private theorem appendIncidence_simple {I V : Type*} [DecidableEq I] {rows : I → List V}
    (simple : ∀ r, (rows r).Nodup) {i : I} {x : V} (fresh : x ∉ rows i) :
    ∀ r, (appendIncidence rows i x r).Nodup := by
  intro r
  by_cases eq : r = i
  · subst r
    simp only [appendIncidence,Function.update_self,List.nodup_append,List.nodup_singleton,true_and]
    exact ⟨simple i,fun a am b bm eq => fresh (by simpa using (List.mem_singleton.mp bm) ▸ eq ▸ am)⟩
  · simpa only [appendIncidence,Function.update_of_ne eq] using simple r

/-- At an indexed maximum, each missing incidence has a short route to
its endpoint before the incidence is added. -/
theorem indexed_maximum_short_incidence_walk {n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
    (simple : ∀ r, (rows r).Nodup) (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ r, (other r).Nodup) → localOrderAdmissible half k other →
      (∑ r, (other r).length) ≤ ∑ r, (rows r).length)
    (i : Fin p) (x : Fin n) (fresh : x ∉ rows i) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x), w.length+1 ≤ 2*k := by
  classical
  by_contra absent
  have legal := localOrderAdmissible_appendIncidence i x free (fun w => lt_of_not_ge fun fit => absent ⟨w,fit⟩)
  have maximal := maximum _ (appendIncidence_simple simple fresh) legal
  rw [appendIncidence_balance] at maximal
  omega

/-- In a family excluding half-bridges through size two, a new simple row
of length at least two stays distinct from all unchanged distinct rows. -/
theorem distinct_of_single_row_change {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows updated : I → List V} {k : ℕ} (i : I) (distinct : Function.Injective rows)
    (same : ∀ j, j ≠ i → updated j = rows j) (simple : (updated i).Nodup)
    (long : 2 ≤ (updated i).length) (two : 2 ≤ k)
    (halfFree : HalfBridgeFree (SourceAudit.BeforeIn updated) k) : Function.Injective updated := by
  let a := (updated i)[0]'(by omega)
  let b := (updated i)[1]'(by omega)
  have compare : SourceAudit.BeforeIn updated i a b := by
    refine ⟨List.getElem_mem _,List.getElem_mem _,?_⟩
    simpa only [a,b,simple.idxOf_getElem] using (show (0:ℕ) < 1 by decide)
  have different (j : I) (outside : j ≠ i) (eq : updated i = updated j) : False := by
    have parallel : SourceAudit.BeforeIn updated j a b := by
      unfold SourceAudit.BeforeIn at *
      rwa [← eq]
    exact no_parallel_list_steps halfFree two outside.symm compare parallel
  intro r s eq
  by_cases hr : r = i <;> by_cases hs : s = i
  · exact hr.trans hs.symm
  · subst r
    exact (different s hs eq).elim
  · subst s
    exact (different r hr eq.symm).elim
  · apply distinct
    rwa [same r hr,same s hs] at eq

/-- The same saturation holds for distinct nonempty families. At cutoff
at least two, a new row of length at least two cannot equal another row. -/
theorem literal_maximum_short_incidence_walk {n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
    (simple : ∀ r, (rows r).Nodup) (nonempty : ∀ r, rows r ≠ []) (distinct : Function.Injective rows)
    (two : 2 ≤ k) (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ r, (other r).Nodup) → (∀ r, other r ≠ []) →
      Function.Injective other → localOrderAdmissible half k other →
      (∑ r, (other r).length) ≤ ∑ r, (rows r).length)
    (i : Fin p) (x : Fin n) (fresh : x ∉ rows i) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr x), w.length+1 ≤ 2*k := by
  classical
  by_contra absent
  let updated := appendIncidence rows i x
  have legal : localOrderAdmissible half k updated :=
    localOrderAdmissible_appendIncidence i x free (fun w => lt_of_not_ge fun fit => absent ⟨w,fit⟩)
  have simpleUpdated : ∀ r, (updated r).Nodup := appendIncidence_simple simple fresh
  have halfFree : HalfBridgeFree (SourceAudit.BeforeIn updated) k := by
    cases half
    · exact BridgeFree.halfFree legal
    · exact legal
  have newRow : updated i = rows i ++ [x] := by simp [updated,appendIncidence]
  have same (r) (outside : r ≠ i) : updated r = rows r := by
    simp only [updated,appendIncidence,Function.update_of_ne outside]
  have long : 2 ≤ (updated i).length := by
    have pos := List.length_pos_of_ne_nil (nonempty i)
    rw [newRow,List.length_append,List.length_singleton]
    omega
  have nonemptyUpdated (r) : updated r ≠ [] := by
    by_cases eq : r = i
    · subst r
      intro nil
      simp [nil] at long
    · simpa only [same r eq] using nonempty r
  have distinctUpdated := distinct_of_single_row_change i distinct same (simpleUpdated i) long two halfFree
  have maximal := maximum updated simpleUpdated nonemptyUpdated distinctUpdated legal
  change (∑ r, (appendIncidence rows i x r).length) ≤ ∑ r, (rows r).length at maximal
  rw [appendIncidence_balance] at maximal
  omega

end OnlineReachabilityPreservers
