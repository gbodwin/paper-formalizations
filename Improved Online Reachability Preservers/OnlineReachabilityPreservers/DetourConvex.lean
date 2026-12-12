import OnlineReachabilityPreservers.DetourCycles

/-! Convex row splitting with cycles excluded only through max 2 (k-3). -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
open Finset

theorem half_convex
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (convex : ∀ j {u v w}, u ∈ pieces j → w ∈ pieces j →
      Before rows (parent j) u v → Before rows (parent j) v w → v ∈ pieces j)
    (free : localOrderAdmissible true k rows)
    (noCycle : ∀ n, 2 ≤ n → n ≤ max 2 (k-3) → IsEmpty (DirectedComparisonCycle rows n)) :
    localOrderAdmissible true k pieces := by
  classical
  intro d short bridge earlier
  have two : 2 ≤ k := by omega
  let mapped (t : Fin (d+1)) := parent (bridge.arc t)
  let endPos : Fin (d+2) := Fin.last (d+1)
  have arcSteps (t : Fin (d+1)) : Before rows (mapped t) (bridge.vertex t.castSucc) (bridge.vertex t.succ) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) (bridge.arcStep t)
  have riverStep : Before rows (parent bridge.river) (bridge.vertex 0) (bridge.vertex endPos) :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub _) bridge.riverStep
  have noBackward {r : I} {s t : Fin (d+2)} (order : s < t)
      (size : t.val-s.val+1 ≤ max 2 (k-3)) : ¬ Before rows r (bridge.vertex t) (bridge.vertex s) := by
    intro reverse
    obtain ⟨m,lo,small,cycle,_,_⟩ :=
      comparison_cycle_of_backward_step_along_chain bridge.vertex mapped arcSteps s t order r reverse
    exact (noCycle m lo (small.trans size)).false cycle
  have outside (j : Fin (d+1)) (touch : j.val = 0 ∨ j.val = d) :
      parent bridge.river ≠ mapped j := by
    intro same
    have separate {z} (memR : z ∈ pieces bridge.river) (memA : z ∈ pieces (bridge.arc j)) : False :=
      disjoint (bridge.river_ne_arc j) same memR memA
    rcases touch with eq|eq
    · have pos : j.castSucc = 0 := Fin.ext eq
      exact separate (pos.symm ▸ bridge.riverStep.1) (bridge.arcStep j).1
    · have pos : j.succ = endPos := Fin.ext (by change j.val+1=d+1; omega)
      exact separate (pos.symm ▸ bridge.riverStep.2.1) (bridge.arcStep j).2.1
  have doesNotShare {j : Fin (d+1)} (boundary : j.val = 0 ∨ j.val = d)
      (a : bridge.vertex j.castSucc ∈ rows (parent bridge.river))
      (b : bridge.vertex j.succ ∈ rows (parent bridge.river)) : False := by
    rcases listBefore_total (paths := rows) a b (listBefore_ne (arcSteps j)) with f|r
    · exact no_parallel_list_steps free two (outside j boundary) f (arcSteps j)
    exact noBackward (show j.castSucc < j.succ from Fin.castSucc_lt_succ) (by change j.val+1-j.val+1 ≤ _; omega) r
  have endpointsApart : mapped 0 ≠ mapped (Fin.last d) := by
    intro same
    have last : bridge.vertex endPos ∈ rows (mapped 0) := same.symm ▸ (arcSteps (Fin.last d)).2.1
    rcases listBefore_total (paths := rows) (arcSteps 0).1 last (listBefore_ne riverStep) with f|r
    · exact no_parallel_list_steps free two (outside 0 (.inl rfl)) riverStep f
    obtain ⟨m,lo,small,cycle,_,_⟩ := comparison_cycle_of_backward_step_along_chain
      (fun t : Fin 2 => if t = 0 then bridge.vertex 0 else bridge.vertex endPos)
      (fun _ : Fin 1 => parent bridge.river) (by intro j; fin_cases j; exact riverStep)
      0 1 (by decide) (mapped 0) r
    exact (noCycle m lo (small.trans (by change 1-0+1 ≤ _; omega))).false cycle
  have offRiver (j : Fin (d+1)) : parent bridge.river ≠ mapped j := by
    intro same
    have separate {z} (memR : z ∈ pieces bridge.river) (memA : z ∈ pieces (bridge.arc j)) : False :=
      disjoint (bridge.river_ne_arc j) same memR memA
    have lo : 0 < j.val := Nat.pos_of_ne_zero (fun e => outside j (.inl e) same)
    have hi : j.val < d := by
      have ne : j.val ≠ d := fun e => outside j (.inr e) same
      have := j.isLt
      omega
    have oldArc : Before rows (parent bridge.river) (bridge.vertex j.castSucc) (bridge.vertex j.succ) :=
      same.symm ▸ arcSteps j
    have left : j.val ≠ 1 := by
      intro e
      have pos : (0 : Fin (d+1)).succ = j.castSucc := Fin.ext e.symm
      exact doesNotShare (j := 0) (.inl rfl) riverStep.1 (pos.symm ▸ oldArc.1)
    have right : j.val+1 ≠ d := by
      intro e
      have pos : j.succ = (Fin.last d).castSucc := Fin.ext e
      exact doesNotShare (j := Fin.last d) (.inr rfl) (pos ▸ oldArc.2.1) riverStep.2.1
    have entry : Before rows (parent bridge.river) (bridge.vertex 0) (bridge.vertex j.castSucc) :=
      (listBefore_total (paths := rows) riverStep.1 oldArc.1 (bridge.distinctVertices.ne
        (show (0 : Fin (d+2)) < j.castSucc from lo).ne)).resolve_right
        (noBackward lo (by change j.val-0+1 ≤ _; omega))
    have exit : Before rows (parent bridge.river) (bridge.vertex j.castSucc) (bridge.vertex endPos) := by
      have diff : bridge.vertex j.castSucc ≠ bridge.vertex endPos :=
        bridge.distinctVertices.ne (fun eq => by have rank := congrArg Fin.val eq; change j.val=d+1 at rank; omega)
      rcases listBefore_total oldArc.1 riverStep.2.1 diff with forward | reverse
      · exact forward
      · have later : Before rows (parent bridge.river) (bridge.vertex endPos) (bridge.vertex j.succ) :=
          ⟨reverse.1,oldArc.2.1,reverse.2.2.trans oldArc.2.2⟩
        have order : j.succ < endPos := by change j.val+1<d+1; omega
        exact (noBackward order (by change d+1-(j.val+1)+1 ≤ _; omega) later).elim
    exact separate (convex bridge.river bridge.riverStep.1 bridge.riverStep.2.1 entry exit) (bridge.arcStep j).1
  let positionUsed (r : I) (s : Fin (d+2)) : Prop :=
    if r = parent bridge.river then s = 0 ∨ s = endPos
    else ∃ t, mapped t = r ∧ (t.castSucc = s ∨ t.succ = s)
  let positions (r : I) := Finset.univ.filter (positionUsed r)
  have ordinalRiver : PathBefore positions (parent bridge.river) 0 endPos := by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by change 0 < d+1; omega⟩
    · simp [positionUsed]
    · simp [positionUsed]
  have ordinalArcs (j : Fin (d+1)) : PathBefore positions (mapped j) j.castSucc j.succ := by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Fin.castSucc_lt_succ⟩
    · simp only [positionUsed,ite_eq_right (offRiver j).symm]
      exact ⟨j,rfl,Or.inl rfl⟩
    · simp only [positionUsed,ite_eq_right (offRiver j).symm]
      exact ⟨j,rfl,Or.inr rfl⟩
  have forward {r : I} {s t : Fin (d+2)} (comparison : PathBefore positions r s t) :
      Before rows r (bridge.vertex s) (bridge.vertex t) := by
    have first := (Finset.mem_filter.mp comparison.1).2
    have second := (Finset.mem_filter.mp comparison.2.1).2
    have less : s.val<t.val := comparison.2.2
    by_cases river : r = parent bridge.river
    · subst r
      simp only [positionUsed,ite_eq_left rfl] at first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact (lt_irrefl _ less).elim
      · exact riverStep
      · exact (not_lt_of_ge (Fin.zero_le _)) comparison.2.2 |>.elim
      · exact (lt_irrefl _ less).elim
    · simp only [positionUsed,ite_eq_right river] at first second
      obtain ⟨p,pOwner,pEnd⟩ := first
      obtain ⟨q,qOwner,qEnd⟩ := second
      have same := pOwner.trans qOwner.symm
      have notExtreme : ¬ (p.val=0 ∧ q.val=d) := by
        intro ⟨first,last⟩
        have pFirst : p = 0 := Fin.ext first
        have qLast : q = Fin.last d := Fin.ext last
        exact endpointsApart (by simpa only [pFirst,qLast] using same)
      have pFit := p.isLt
      have qFit := q.isLt
      have m1 : Before rows r (bridge.vertex p.castSucc) (bridge.vertex p.succ) := pOwner ▸ arcSteps p
      have m2 : Before rows r (bridge.vertex q.castSucc) (bridge.vertex q.succ) := qOwner ▸ arcSteps q
      have one : bridge.vertex s ∈ rows r ∧
          (rows r).idxOf (bridge.vertex s) ≤ (rows r).idxOf (bridge.vertex p.succ) := by
        rcases pEnd with rfl|rfl
        · exact ⟨m1.1,m1.2.2.le⟩
        exact ⟨m1.2.1,le_rfl⟩
      have two' : bridge.vertex t ∈ rows r ∧
          (rows r).idxOf (bridge.vertex q.castSucc) ≤ (rows r).idxOf (bridge.vertex t) := by
        rcases qEnd with rfl|rfl
        · exact ⟨m2.1,le_rfl⟩
        exact ⟨m2.2.1,m2.2.2.le⟩
      refine (listBefore_total (paths := rows) one.1 two'.1 (bridge.distinctVertices.ne comparison.2.2.ne)).resolve_right ?_
      intro rev
      have bad : Before rows r (bridge.vertex q.castSucc) (bridge.vertex p.succ) :=
        ⟨m2.1,m1.2.1,two'.2.trans_lt (rev.2.2.trans_le one.2)⟩
      have lt : p.val < q.val := by
        rcases pEnd with rfl|rfl <;> rcases qEnd with rfl|rfl <;> simp only [Fin.val_castSucc,Fin.val_succ] at less
        · omega
        · by_contra! opp
          have eq : p = q := Fin.ext (by omega)
          subst q
          exact lt_asymm m1.2.2 rev.2.2
        · omega
        · omega
      have ne : p.val+1 ≠ q.val := fun eq => listBefore_ne bad (congrArg bridge.vertex (Fin.ext eq.symm))
      exact noBackward (by change p.val+1 < q.val; omega : p.succ < q.castSucc)
        (by change q.val-(p.val+1)+1 ≤ _; omega) bad
  obtain ⟨e,smaller,old,river,last⟩ :=
    OrderedDetour.shorten_indexed (fun s => s) mapped (parent bridge.river) offRiver ordinalRiver ordinalArcs
  let emitted : Bridge (Before rows) e :=
    old.mapVertices bridge.vertex bridge.distinctVertices (fun _ _ _ step => forward step)
  apply free (by omega : e+2 ≤ k) emitted
  apply lt_of_le_of_ne
  · change old.arc _ ≤ old.river
    simpa only [river,last] using ordered earlier.le
  · exact (emitted.river_ne_arc _).symm

open scoped Sigma.Lex in
theorem half_width
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (rows : I → List V) (width : ℕ) {k : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible true k rows)
    (noCycle : ∀ n, 2 ≤ n → n ≤ max 2 (k-3) → IsEmpty (DirectedComparisonCycle rows n)) :
    localOrderAdmissible true k (splitListPaths rows width) := by
  refine half_convex
    (·.fst) (block_parent_mono (fun i => (rows i).toFinset) width)
    simple (fun _ => List.filter_sublist)
    (fun {_ _} ne same {_} first second => splitListPaths_disjoint ne same first second) ?_ free noCycle
  intro j u v w first last uv vw
  have lo : (rows j.fst).idxOf u / width ≤ (rows j.fst).idxOf v / width :=
    Nat.div_le_div_right uv.2.2.le
  have hi : (rows j.fst).idxOf v / width ≤ (rows j.fst).idxOf w / width :=
    Nat.div_le_div_right vw.2.2.le
  rw [(mem_localPathBlock.mp first).2] at lo
  rw [(mem_localPathBlock.mp last).2] at hi
  exact mem_localPathBlock.mpr ⟨uv.2.1,Nat.le_antisymm hi lo⟩

end OnlineReachabilityPreservers.Detour
