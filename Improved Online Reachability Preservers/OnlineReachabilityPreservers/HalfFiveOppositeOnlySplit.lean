import OnlineReachabilityPreservers.IncidenceShortCycleSplitPreservation

/-! Splitting through cutoff five without opposite comparisons. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn

private theorem opposite_steps_impossible {I V : Type*} [DecidableEq V]
    {rows : I → List V}
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u)
    {r s : I} {u v : V} (outward : Before rows r u v) (inward : Before rows s v u) : False := by
  by_cases same : r = s
  · exact outward.2.2.asymm (same.symm ▸ inward).2.2
  · exact noOpposite same outward inward

theorem convex_row_split_projects_bridge_through_five_without_opposite_comparisons
    {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (noParallel : HalfBridgeFree (Before rows) 2)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u)
    {d : ℕ} (small : d ≤ 3) (bridge : Bridge (Before pieces) d) :
    ∃ e ≤ d, ∃ old : Bridge (Before rows) e, old.river = parent bridge.river ∧
      old.arc (Fin.last e) = parent (bridge.arc (Fin.last d)) := by
  let mapped (t : Fin (d+1)) := parent (bridge.arc t)
  let finish : Fin (d+2) := Fin.last (d+1)
  let r := parent bridge.river
  have arcSteps (t : Fin (d+1)) : Before rows (mapped t) (bridge.vertex t.castSucc) (bridge.vertex t.succ) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) (bridge.arcStep t)
  have riverStep : Before rows r (bridge.vertex 0) (bridge.vertex finish) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) bridge.riverStep
  have offFirst : r ≠ mapped 0 := by
    intro same
    exact disjoint (bridge.river_ne_arc 0) same bridge.riverStep.1 (bridge.arcStep 0).1
  have offLast : r ≠ mapped (Fin.last d) := by
    intro same
    have ending : bridge.vertex (Fin.last d).succ ∈ pieces (bridge.arc (Fin.last d)) :=
      (bridge.arcStep (Fin.last d)).2.1
    rw [Fin.succ_last] at ending
    exact disjoint (bridge.river_ne_arc (Fin.last d)) same bridge.riverStep.2.1 ending
  have adjacent (p q : Fin (d+1)) (after : p.val+1=q.val) : mapped p ≠ mapped q := by
    intro same
    have coords : p.succ = q.castSucc := Fin.ext after
    have apart : p ≠ q := fun eq => by subst q; omega
    exact disjoint (bridge.distinctArcs.ne apart) same (bridge.arcStep p).2.1
      (coords.symm ▸ (bridge.arcStep q).1)
  have endpointsApart : mapped 0 ≠ mapped (Fin.last d) := by
    intro same
    have atStart : bridge.vertex 0 ∈ rows (mapped 0) := (arcSteps 0).1
    have atFinish : bridge.vertex finish ∈ rows (mapped 0) := by
      have last := (arcSteps (Fin.last d)).2.1
      rw [Fin.succ_last] at last
      exact same.symm ▸ last
    rcases listBefore_total atStart atFinish (listBefore_ne riverStep) with parallel | back
    · exact no_parallel_list_steps noParallel le_rfl offFirst.symm parallel riverStep
    · exact opposite_steps_impossible noOpposite riverStep back
  have offRiver (j : Fin (d+1)) : r ≠ mapped j := by
    intro same
    have separate {z} (onR : z∈pieces bridge.river) (onA : z∈pieces (bridge.arc j)) : False :=
      disjoint (bridge.river_ne_arc j) same onR onA
    have jPos : 0 < j.val := by
      by_contra! h
      have index : j = 0 := Fin.ext (by change j.val=0; omega)
      exact offFirst (index ▸ same)
    have jInterior : j.val < d := by
      by_contra! h
      have index : j = Fin.last d := Fin.ext (by change j.val=d; have bound := j.isLt; omega)
      exact offLast (index ▸ same)
    have jCases : j.val = 1 ∨ (j.val = 2 ∧ d = 3) := by omega
    have onStep : Before rows r (bridge.vertex j.castSucc) (bridge.vertex j.succ) :=
      same.symm ▸ arcSteps j
    have departureApart : bridge.vertex 0 ≠ bridge.vertex j.castSucc := bridge.distinctVertices.ne (by
      intro equiv
      have values := congrArg Fin.val equiv
      change 0=j.val at values
      omega)
    have finishApart : bridge.vertex j.castSucc ≠ bridge.vertex finish := bridge.distinctVertices.ne (by
      intro equiv
      have values := congrArg Fin.val equiv
      change j.val=d+1 at values
      omega)
    rcases listBefore_total riverStep.1 onStep.1 departureApart with forward | backward
    · rcases listBefore_total onStep.1 riverStep.2.1 finishApart with within | beyond
      · exact separate (convex bridge.river bridge.riverStep.1 bridge.riverStep.2.1 forward within) (bridge.arcStep j).1
      · rcases jCases with first | ⟨second,fullSize⟩
        · have index : (0 : Fin (d+1)).succ = j.castSucc := Fin.ext (by change 1=j.val; omega)
          have comparison : Before rows r (bridge.vertex 0) (bridge.vertex (0 : Fin (d+1)).succ) :=
            ⟨riverStep.1,by rw [index]; exact onStep.1,by rw [index]; exact riverStep.2.2.trans beyond.2.2⟩
          exact no_parallel_list_steps noParallel le_rfl offFirst comparison (arcSteps 0)
        · have index : (Fin.last d).castSucc = j.succ := Fin.ext (by change d=j.val+1; omega)
          have comparison : Before rows r (bridge.vertex finish) (bridge.vertex j.succ) :=
            ⟨beyond.1,onStep.2.1,beyond.2.2.trans onStep.2.2⟩
          have lastStep := arcSteps (Fin.last d)
          rw [index,Fin.succ_last] at lastStep
          exact opposite_steps_impossible noOpposite comparison lastStep
    · rcases jCases with first | ⟨second,fullSize⟩
      · have index : (0 : Fin (d+1)).succ = j.castSucc := Fin.ext (by change 1=j.val; omega)
        have firstStep := arcSteps 0
        rw [index] at firstStep
        exact opposite_steps_impossible noOpposite firstStep backward
      · have otherApart : bridge.vertex j.succ ≠ bridge.vertex 0 := bridge.distinctVertices.ne (by
          intro equiv
          have values := congrArg Fin.val equiv
          change j.val+1=0 at values
          omega)
        rcases listBefore_total onStep.2.1 riverStep.1 otherApart with stays | crosses
        · have index : (Fin.last d).castSucc = j.succ := Fin.ext (by change d=j.val+1; omega)
          have parallel : Before rows r (bridge.vertex j.succ) (bridge.vertex finish) :=
            ⟨stays.1,riverStep.2.1,stays.2.2.trans riverStep.2.2⟩
          have lastStep := arcSteps (Fin.last d)
          rw [index,Fin.succ_last] at lastStep
          exact no_parallel_list_steps noParallel le_rfl offLast parallel lastStep
        · have leftStep : Before rows (mapped j) (bridge.vertex j.castSucc) (bridge.vertex 0) :=
            same ▸ backward
          have rightStep : Before rows (mapped j) (bridge.vertex 0) (bridge.vertex j.succ) :=
            same ▸ crosses
          exact separate bridge.riverStep.1 (convex (bridge.arc j) (bridge.arcStep j).1
            (bridge.arcStep j).2.1 leftStep rightStep)
  by_cases distinct : Function.Injective mapped
  · let old : Bridge (Before rows) d :=
      ⟨bridge.vertex,mapped,r,bridge.distinctVertices,distinct,offRiver,riverStep,arcSteps⟩
    exact ⟨d,le_rfl,old,rfl,rfl⟩
  have repeated : ∃ p q, p < q ∧ mapped p = mapped q := by
    unfold Function.Injective at distinct
    push Not at distinct
    obtain ⟨p,q,same,apart⟩ := distinct
    rcases lt_or_gt_of_ne apart with order | order
    · exact ⟨p,q,order,same⟩
    · exact ⟨q,p,order,same.symm⟩
  obtain ⟨p,q,order,same⟩ := repeated
  have gap : p.val+1 < q.val := by
    by_contra! h
    have lt : p.val<q.val := order
    exact adjacent p q (by omega) same
  have notExtreme : ¬ (p.val=0 ∧ q.val=d) := by
    intro ⟨first,last⟩
    have pFirst : p = 0 := Fin.ext first
    have qLast : q = Fin.last d := Fin.ext last
    exact endpointsApart (by simpa only [pFirst,qLast] using same)
  have all : d=3 ∧ q.val=p.val+2 ∧ (p.val=0 ∨ p.val=1) := by
    have pFit := p.isLt
    have qFit := q.isLt
    omega
  obtain ⟨rfl,distance,start⟩ := all
  have shortcut : Before rows (mapped p) (bridge.vertex p.castSucc) (bridge.vertex q.succ) := by
    have leftStep := arcSteps p
    have rightStep : Before rows (mapped p) (bridge.vertex q.castSucc) (bridge.vertex q.succ) :=
      same.symm ▸ arcSteps q
    by_cases good : (rows (mapped p)).idxOf (bridge.vertex p.castSucc) <
      (rows (mapped p)).idxOf (bridge.vertex q.succ)
    · exact ⟨leftStep.1,rightStep.2.1,good⟩
    have bad : Before rows (mapped p) (bridge.vertex q.castSucc) (bridge.vertex p.succ) :=
      ⟨rightStep.1,leftStep.2.1,rightStep.2.2.trans ((le_of_not_gt good).trans_lt leftStep.2.2)⟩
    let middle : Fin 4 := ⟨p.val+1,by have qFit := q.isLt; omega⟩
    have middleSteps : Before rows (mapped middle) (bridge.vertex p.succ) (bridge.vertex q.castSucc) := by
      have middleStart : middle.castSucc = p.succ := Fin.ext rfl
      have middleEnd : middle.succ = q.castSucc := Fin.ext (by simpa only [middle,Fin.val_succ,Fin.val_castSucc,Nat.add_assoc] using distance.symm)
      simpa only [middleStart,middleEnd] using arcSteps middle
    exact (opposite_steps_impossible noOpposite middleSteps bad).elim
  rcases start with pZero | pOne
  · have pEq : p = 0 := Fin.ext pZero
    have qEq : q = 2 := Fin.ext (by change q.val=2; omega)
    subst p
    subst q
    have different : mapped 0 ≠ mapped 3 := fun eq =>
      adjacent 2 3 (by decide) (same.symm.trans eq)
    let b := threeListBridge different (offRiver 0) (offRiver 3) shortcut (arcSteps 3) riverStep
    exact ⟨1,by decide,b,rfl,rfl⟩
  · have pEq : p = 1 := Fin.ext pOne
    have qEq : q = 3 := Fin.ext (by change q.val=3; omega)
    subst p
    subst q
    let b := threeListBridge (adjacent 0 1 (by decide)) (offRiver 0) (offRiver 1) (arcSteps 0) shortcut riverStep
    exact ⟨1,by decide,b,rfl,same⟩


/-- Excluding opposite comparisons suffices for consecutive splitting
through cutoff five. The comparison graph can still contain triangles. -/
theorem localOrderAdmissible_of_convex_split_through_five_without_opposite_comparisons
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {half : Bool} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (free : localOrderAdmissible half k rows)
    (small : k ≤ 5)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    localOrderAdmissible half k pieces := by
  have forbidden {d : ℕ} (fit : d+2 ≤ k) (bridge : Bridge (Before pieces) d)
      (mode : half = false ∨ bridge.arc (Fin.last d) < bridge.river) : False := by
    have noParallel : HalfBridgeFree (Before rows) 2 := by
      have halfFree : HalfBridgeFree (Before rows) k := by
        cases half
        · exact free.halfFree
        · exact free
      intro e size b violates
      exact halfFree (by omega) b violates
    obtain ⟨e,bound,old,river,last⟩ :=
      convex_row_split_projects_bridge_through_five_without_opposite_comparisons parent simple sub
        disjoint convex noParallel noOpposite (by omega) bridge
    have fits : e+2 ≤ k := by omega
    cases half
    · exact (free fits).false old
    · apply free fits old
      apply lt_of_le_of_ne
      · simpa only [river,last] using ordered (mode.resolve_left (by decide)).le
      · exact (old.river_ne_arc (Fin.last e)).symm
  cases half
  · exact fun d size => ⟨fun b => forbidden size b (Or.inl rfl)⟩
  · exact fun d size b early => forbidden size b (Or.inr early)


open scoped Sigma.Lex in
/-- Ordinary consecutive width blocks satisfy the convex-piece conditions. -/
theorem splitListPaths_admissible_through_five_without_opposite_comparisons
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (rows : I → List V) (width : ℕ) {half : Bool} {k : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    localOrderAdmissible half k (splitListPaths rows width) := by
  refine localOrderAdmissible_of_convex_split_through_five_without_opposite_comparisons
    (·.fst) (block_parent_mono (fun i => (rows i).toFinset) width)
    simple (fun _ => List.filter_sublist)
    (fun {_ _} ne same {_} first second => splitListPaths_disjoint ne same first second)
    ?_ free small (fun different outward => noOpposite different outward)
  intro j u v w first last uv vw
  have lo : (rows j.fst).idxOf u / width ≤ (rows j.fst).idxOf v / width :=
    Nat.div_le_div_right uv.2.2.le
  have hi : (rows j.fst).idxOf v / width ≤ (rows j.fst).idxOf w / width :=
    Nat.div_le_div_right vw.2.2.le
  have inFirst : (rows j.fst).idxOf u / width = j.snd.val := (mem_localPathBlock.mp first).2
  have inLast : (rows j.fst).idxOf w / width = j.snd.val := (mem_localPathBlock.mp last).2
  exact mem_localPathBlock.mpr ⟨uv.2.1,Nat.le_antisymm (hi.trans_eq inLast) (inFirst.symm.trans_le lo)⟩

open scoped Sigma.Lex in
/-- Through cutoff five, absence of opposite comparisons is enough
for both ordinary splits and the frozen cleaning after an earlier loss. -/
theorem regularization_list_frozen_without_opposite_comparisons_through_five_of_mass
    {n p k M retention : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u)
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  have projected {i u v} (comparison : Before copies i u v) : Before rows i u.fst v.fst :=
    splitListVertices_step (simple i) comparison
  have noCycle (j : ℕ) (two : 2 ≤ j) (bound : j ≤ 2) :
      IsEmpty (DirectedComparisonCycle rows j) := ⟨fun cycle => by
    have eq : j = 2 := by omega
    obtain ⟨r,s,u,v,different,outward,inward⟩ := (eq ▸ cycle : DirectedComparisonCycle rows 2).has_opposite_comparisons
    exact noOpposite different outward inward⟩
  have copied : localOrderAdmissible half k copies := by
    cases half
    · exact free.split_list_vertices_any (·.fst) (fun {_ _ _} => projected)
    · have safe : NoShortSplitReturn copies (·.fst) 2 :=
        noShortSplitReturn_of_no_short_directed_comparison_cycles (copies := copies)
          (·.fst) (fun {_ _ _} => projected) noCycle
      have returnSafe : NoShortSplitReturn copies (·.fst) (k-3) :=
        fun vertex row len steps eq => safe vertex row (by omega) steps eq
      exact free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => projected) returnSafe
  have compatible := splitListPaths_admissible_through_five_without_opposite_comparisons copies L
    (fun i => splitListVertices_simple rows D i (simple i)) copied small
    (fun {_ _ _ _} different outward inward => noOpposite different (projected outward) (projected inward))
  exact regularization_list_frozen_after_width_blocks_of_mass rows simple compatible hn hp dense long upper lower


/-- Through cutoff five, opposite-free indexed rows can be cleaned at
their original averages with retention at least one sixteenth. -/
theorem regularization_list_frozen_without_opposite_comparisons_through_five
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_without_opposite_comparisons_through_five_of_mass rows simple free small
    hn hp dense long (fun {_ _ _ _} different => noOpposite different) le_rfl (by omega)

/-- The same opposite-free cleaning has a distinct nonempty witness
when the input is distinct and nonempty and the cutoff is at least two. -/
theorem regularization_literal_frozen_without_opposite_comparisons_through_five
    {n p k : ℕ} {half : Bool} (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k) (small : k ≤ 5) (dense : n ≤ ∑ i, (rows i).length)
    (noOpposite : ∀ {r s u v}, r ≠ s → Before rows r u v → ¬ Before rows s v u) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 16*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨n',nv,p',pq,clean,injective,present,simple,admissible,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 16) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free two hn hp dense (by decide)
      (fun long => regularization_list_frozen_without_opposite_comparisons_through_five rows
        (fun i => (valid i).2) free small hn hp dense long
        (fun {_ _ _ _} different => noOpposite different))
  exact ⟨n',nv,p',pq,clean,injective,fun i => ⟨present i,simple i⟩,admissible,lower,upper,caps⟩

end OnlineReachabilityPreservers
