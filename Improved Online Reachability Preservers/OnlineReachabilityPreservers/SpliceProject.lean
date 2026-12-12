import OnlineReachabilityPreservers.SpliceInterval
import OnlineReachabilityPreservers.DetourConvex

/-! Project a half bridge from separated pieces using only short crossed returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
local notation "Before" => SourceAudit.BeforeIn
open Finset

theorem project
    {I J V : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {j t}, j ≠ t → parent j = parent t → ∀ {v}, v ∈ pieces j → v ∉ pieces t)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) y x))
    (free : localOrderAdmissible true k rows) (large : 6 ≤ k)
    (safe : Safe rows pieces parent (k-4)) :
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
  have pass : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y :=
    fun i _ _ step => listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub i) step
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
  have endpointsApart : mapped 0 ≠ mapped (Fin.last d) := by
    intro same
    have last : bridge.vertex endPos ∈ rows (mapped 0) := same.symm ▸ (arcSteps (Fin.last d)).2.1
    rcases listBefore_total (paths := rows) (arcSteps 0).1 last (listBefore_ne riverStep) with f|r
    · exact no_parallel_list_steps free two (outside 0 (.inl rfl)) riverStep f
    have ne : (0 : Fin (d+1)) ≠ Fin.last d := by
      intro eq
      have zero : d = 0 := (congrArg Fin.val eq).symm
      subst d
      exact lt_asymm (arcSteps 0).2.2 r.2.2
    exact blocked safe pass (bridge.distinctArcs.ne ne) same
      (bridge.arcStep 0).1 (bridge.arcStep (Fin.last d)).2.1 (.single bridge.riverStep)
      (by simp) (by simp; omega) (by simp [Ne.symm (bridge.river_ne_arc 0)])
      (by simp [Ne.symm (bridge.river_ne_arc (Fin.last d))]) r
  have offRiver (j : Fin (d+1)) : parent bridge.river ≠ mapped j := by
    intro same
    have lo : 0 < j.val := Nat.pos_of_ne_zero (fun e => outside j (.inl e) same)
    have hi : j.val < d := by
      have ne : j.val ≠ d := fun e => outside j (.inr e) same
      have := j.isLt
      omega
    rcases separated (bridge.river_ne_arc j) same with after|prior
    · have left : j.val ≠ 1 := by
        intro e
        have pos : (0 : Fin (d+1)).succ = j.castSucc := Fin.ext e.symm
        have step := after bridge.riverStep.1 (bridge.arcStep j).1
        rw [← pos] at step
        exact no_parallel_list_steps free two (outside 0 (.inl rfl)) step (arcSteps 0)
      have rev := after bridge.riverStep.2.1 (bridge.arcStep j).2.1
      exact interval safe pass bridge (Ne.symm (bridge.river_ne_arc j)) same.symm
        (bridge.arcStep j).2.1 bridge.riverStep.2.1 (by change j.val+1 < d+1; omega)
        (by change d+1-(j.val+1) ≤ _; omega)
        (fun q lo' _ => ⟨bridge.distinctArcs.ne (by intro e; subst q; simp at lo'),
          bridge.river_ne_arc q⟩) (by rw [← show parent bridge.river = parent (bridge.arc j) from same]; exact rev)
    have right : j.val+1 ≠ d := by
      intro e
      have pos : j.succ = (Fin.last d).castSucc := Fin.ext e
      have step := prior bridge.riverStep.2.1 (bridge.arcStep j).2.1
      rw [pos] at step
      exact no_parallel_list_steps free two (outside (Fin.last d) (.inr rfl)) step (arcSteps (Fin.last d))
    exact interval safe pass bridge (bridge.river_ne_arc j) same bridge.riverStep.1
      (bridge.arcStep j).1 lo (by change j.val-0 ≤ _; omega)
      (fun q _ hi' => ⟨bridge.river_ne_arc q,
        bridge.distinctArcs.ne (by intro e; subst q; simp at hi')⟩)
      (prior bridge.riverStep.1 (bridge.arcStep j).1)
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
      exact interval safe pass bridge (bridge.distinctArcs.ne (show p < q from lt).ne) same
        (bridge.arcStep p).2.1 (bridge.arcStep q).1
        (by change p.val+1 < q.val; omega) (by change q.val-(p.val+1) ≤ _; omega)
        (fun j lo hi => ⟨bridge.distinctArcs.ne (by intro eq; subst j; simp at lo),
          bridge.distinctArcs.ne (by intro eq; subst j; simp at hi)⟩)
        (show Before rows (mapped p) _ _ by rw [pOwner]; exact bad)
  obtain ⟨e,smaller,old,river,last⟩ :=
    OrderedDetour.shorten_indexed (fun s => s) mapped (parent bridge.river) offRiver ordinalRiver ordinalArcs
  let emitted : Bridge (Before rows) e :=
    old.mapVertices bridge.vertex bridge.distinctVertices (fun _ _ _ step => forward step)
  apply free (by omega : e+2 ≤ k) emitted
  apply lt_of_le_of_ne
  · change old.arc _ ≤ old.river
    simpa only [river,last] using ordered earlier.le
  · exact (emitted.river_ne_arc _).symm

end OnlineReachabilityPreservers.Detour.Splice
