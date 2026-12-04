import OnlineReachabilityPreservers.HalfFiveReciprocalIncidenceGraph

/-! Convert joint residual incidence selection into the required half-five sublists. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

/-- The incidences kept unconditionally by the compatible marks. -/
noncomputable def protectedIncidenceCount {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (marked : Fin p → V → Option (Fin p)) : ℕ :=
  ∑ i, ((rows i).toFinset.filter fun x => marked i x ≠ none).card

/-- Transfer the residual selection and its charged loss to the actual rows,
while retaining every marked incidence. -/
theorem exists_local_opposite_partner_sublists_of_reciprocal_selection_with_loss {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (loss : ℕ)
    (selection :
      let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
      let mate := residualIncidenceMate two compatible
      let graph := residualIncidenceGraph rows marked
      ∃ kept : Finset (ResidualRowIncidence rows marked),
        3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card + 3*loss ∧
        ∀ d e : graph.Dart, d.fst = e.fst →
          d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
          (mate d).fst ∈ kept → (mate d).snd ∈ kept →
          (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) + 2*protectedIncidenceCount rows marked ≤
        5*(∑ i, (kept i).length) + 3*loss := by
  classical
  let W := ResidualRowIncidence rows marked
  let G := residualIncidenceGraph rows marked
  let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
  let mate := residualIncidenceMate two compatible
  obtain ⟨select,mass,safe⟩ := selection
  let chosen (i : Fin p) := (select.filter fun a : W => a.val.1 = i).image (fun a : W => a.val.2)
  let original (i : Fin p) := (rows i).toFinset.filter (fun x => marked i x = none)
  let preserved (i : Fin p) := (rows i).toFinset.filter (fun x => marked i x ≠ none)
  have selected {i : Fin p} {x : V} (on : x ∈ chosen i) :
      ∃ h : x ∈ rows i ∧ marked i x = none, (⟨(i,x),h⟩ : W) ∈ select := by
    obtain ⟨a,present,same⟩ := mem_image.mp on
    have whereRow := (mem_filter.mp present).2
    have prop : x ∈ rows i ∧ marked i x = none := by simpa only [whereRow,same] using a.property
    have eq : a = (⟨(i,x),prop⟩ : W) := Subtype.ext (Prod.ext whereRow same)
    exact ⟨prop,eq ▸ (mem_filter.mp present).1⟩
  have isSelected {i : Fin p} {x : V} (prop : x ∈ rows i ∧ marked i x = none) :
      x ∈ chosen i ↔ (⟨(i,x),prop⟩ : W) ∈ select := by
    constructor
    · intro on
      obtain ⟨_,pick⟩ := selected on
      exact pick
    · intro on
      exact mem_image.mpr ⟨⟨(i,x),prop⟩,mem_filter.mpr ⟨on,rfl⟩,rfl⟩
  have chosenProp {i : Fin p} {x : V} (on : x ∈ chosen i) : x ∈ rows i ∧ marked i x = none := by
    obtain ⟨prop,_⟩ := selected on
    exact prop
  let kept (i : Fin p) := (rows i).filter fun x => decide (x ∈ chosen i ∨ marked i x ≠ none)
  have sub (i : Fin p) : (kept i).Sublist (rows i) := List.filter_sublist
  have present {i x} : x ∈ kept i ↔ x ∈ rows i ∧ (x ∈ chosen i ∨ marked i x ≠ none) := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
  have chosenOf {i x} (on : x ∈ kept i) (no : marked i x = none) : x ∈ chosen i :=
    (present.mp on).2.resolve_right (fun off => off no)
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  have liftType {i j : Fin p} {x y : V}
      (fwd : Before kept i x y) (rev : Before kept j y x)
      (noneIX : marked i x = none) (noneIY : marked i y = none)
      (noneJX : marked j x = none) (noneJY : marked j y = none) :
      ∃ d : G.Dart, d.fst.val = (i,x) ∧ d.snd.val = (i,y) ∧ d.fst ∈ select ∧ d.snd ∈ select ∧
          (mate d).fst ∈ select ∧ (mate d).snd ∈ select := by
    let ix : W := ⟨(i,x),(present.mp fwd.1).1,noneIX⟩
    let iy : W := ⟨(i,y),(present.mp fwd.2.1).1,noneIY⟩
    let jx : W := ⟨(j,x),(present.mp rev.2.1).1,noneJX⟩
    let jy : W := ⟨(j,y),(present.mp rev.1).1,noneJY⟩
    let d : G.Dart := ⟨(ix,iy),rfl,⟨j,Or.inl ⟨lift fwd,lift rev⟩⟩,noneIX,noneIY⟩
    have apart : j ≠ i := fun eq => lt_asymm (lift fwd).2.2 (eq ▸ (lift rev).2.2)
    have rowEq : (mate d).fst.val.1 = j :=
      residualIncidenceMate_row_eq two compatible d j apart (Or.inl ⟨lift fwd,lift rev⟩)
        ⟨⟨i,Or.inr ⟨lift fwd,lift rev⟩⟩,noneJX,noneJY⟩
    have mateSpec := residualIncidenceMate_spec two compatible d
    have eqX : (mate d).fst = jx := Subtype.ext (Prod.ext rowEq mateSpec.2.2.1)
    have eqY : (mate d).snd = jy := Subtype.ext
      (Prod.ext ((mate d).adj.1.symm.trans rowEq) mateSpec.2.2.2)
    refine ⟨d,rfl,rfl, (isSelected ix.property).mp (chosenOf fwd.1 noneIX),
      (isSelected iy.property).mp (chosenOf fwd.2.1 noneIY),?_,?_⟩
    · rw [eqX]
      exact (isSelected jx.property).mp (chosenOf rev.2.1 noneJX)
    · rw [eqY]
      exact (isSelected jy.property).mp (chosenOf rev.1 noneJY)
  have classify {i j : Fin p} {x y : V} (witness : OppositeEdgeWitness kept i j x y) :
      marked i x = some j ∨
        ∃ d : G.Dart, d.fst.val = (i,x) ∧ d.snd.val = (i,y) ∧ d.fst ∈ select ∧ d.snd ∈ select ∧
          (mate d).fst ∈ select ∧ (mate d).snd ∈ select := by
    rcases witness with ⟨fwd,rev⟩ | ⟨rev,fwd⟩
    · rcases compatible (lift fwd) (lift rev) with ⟨ix,iy,jx,jy⟩ | ⟨tag,_,_,_⟩
      · exact Or.inr (liftType fwd rev ix iy jx jy)
      · exact Or.inl tag
    · rcases compatible (lift rev) (lift fwd) with ⟨jx,jy,ix,iy⟩ | ⟨_,_,tag,_⟩
      · obtain ⟨d,ds,de,sx,sy,mx,my⟩ := liftType fwd rev iy ix jy jx
        have flip : mate d.symm = (mate d).symm := residualIncidenceMate_reverses two compatible d
        refine Or.inr ⟨d.symm,de,ds,sy,sx,?_,?_⟩
        · rw [flip]
          exact my
        · rw [flip]
          exact mx
      · exact Or.inl tag
  refine ⟨kept,sub,fun _ _ on yes => present.mpr ⟨on,Or.inr yes⟩,?_,?_⟩
  · intro x i j k ij ik
    obtain ⟨y,yPart⟩ := ij
    obtain ⟨z,zPart⟩ := ik
    rcases classify yPart with markedJ | ⟨d,ds,de,dx,dy,djx,djy⟩ <;>
      rcases classify zPart with markedK | ⟨e,es,ee,ex,ey,ekx,eky⟩
    · exact Option.some.inj (markedJ.symm.trans markedK)
    · have noMark := e.fst.property.2
      rw [es] at noMark
      simp [noMark] at markedJ
    · have noMark := d.fst.property.2
      rw [ds] at noMark
      simp [noMark] at markedK
    · have eq : d.fst = e.fst := Subtype.ext (ds.trans es.symm)
      have sameNeighbor := safe d e eq dx dy ey djx djy ekx eky
      have sameLabel : y = z := congrArg Prod.snd (de.symm.trans ((congrArg Subtype.val sameNeighbor).trans ee))
      subst z
      by_contra distinct
      rcases yPart with ⟨fwdJ,bwdJ⟩ | ⟨bwdJ,fwdJ⟩ <;>
        rcases zPart with ⟨fwdK,bwdK⟩ | ⟨bwdK,fwdK⟩
      · exact no_parallel_list_steps two (by decide) distinct (lift bwdJ) (lift bwdK)
      · exact lt_asymm fwdJ.2.2 fwdK.2.2
      · exact lt_asymm fwdJ.2.2 fwdK.2.2
      · exact no_parallel_list_steps two (by decide) distinct (lift bwdJ) (lift bwdK)
  · let rowOf (a : W) := a.val.1
    let label (a : W) := a.val.2
    have labelInj (s : Finset W) (i : Fin p) :
        Set.InjOn label ↑(s.filter fun a => rowOf a = i) := by
      intro a ha b hb eq
      exact Subtype.ext (Prod.ext (((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm) eq)
    have chosenCount : select.card = ∑ i, (chosen i).card := by
      calc
        _ = ∑ i : Fin p, (select.filter fun a => rowOf a = i).card :=
          card_eq_sum_card_fiberwise (f := rowOf) (t := univ) (fun _ _ => mem_univ _)
        _ = _ := sum_congr rfl fun i _ => (card_image_of_injOn (labelInj select i)).symm
    have allChosen (i : Fin p) : ((univ : Finset W).filter fun a => rowOf a = i).image label = original i := by
      ext x
      constructor
      · intro on
        obtain ⟨a,belongs,eq⟩ := mem_image.mp on
        have eqRow := (mem_filter.mp belongs).2
        have bounds : x ∈ rows i ∧ marked i x = none := by
          simpa only [show a.val.1=i from eqRow, show a.val.2=x from eq] using a.property
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr bounds.1,bounds.2⟩
      · intro on
        have bounds := mem_filter.mp on
        exact mem_image.mpr ⟨⟨(i,x),List.mem_toFinset.mp bounds.1,bounds.2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    have originalCount : Fintype.card W = ∑ i, (original i).card := by
      rw [← card_univ]
      calc
        _ = ∑ i : Fin p, ((univ : Finset W).filter fun a => rowOf a = i).card :=
          card_eq_sum_card_fiberwise (f := rowOf) (t := univ) (fun _ _ => mem_univ _)
        _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          rw [← allChosen i,card_image_of_injOn (labelInj univ i)]
    have originalSplit (i : Fin p) : (rows i).length = (original i).card + (preserved i).card :=
      (List.toFinset_card_of_nodup (simple i)).symm.trans
        (card_filter_add_card_filter_not (fun x => marked i x = none)).symm
    have keptSplit (i : Fin p) : (kept i).length = (chosen i).card + (preserved i).card := by
      have union : (kept i).toFinset = chosen i ∪ preserved i := by
        ext x
        simp only [List.mem_toFinset,present,mem_union,preserved,mem_filter]
        constructor
        · rintro ⟨inRow,on | tag⟩
          · exact Or.inl on
          · exact Or.inr ⟨inRow,tag⟩
        · rintro (on | ⟨inRow,tag⟩)
          · exact ⟨(chosenProp on).1,Or.inl on⟩
          · exact ⟨inRow,Or.inr tag⟩
      have disj : Disjoint (chosen i) (preserved i) := Finset.disjoint_left.mpr
        fun _ on other => (mem_filter.mp other).2 (chosenProp on).2
      rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),union,card_union_of_disjoint disj]
    change 3*Fintype.card W ≤ 5*select.card + 3*loss at mass
    have protectedMass : protectedIncidenceCount rows marked = ∑ i, (preserved i).card := by
      unfold protectedIncidenceCount
      apply sum_congr rfl
      intro i _
      apply congrArg Finset.card
      ext x
      simp [preserved]
    rw [protectedMass]
    simp only [originalSplit,keptSplit,sum_add_distrib,← originalCount,← chosenCount]
    omega

/-- Keep every marked incidence and at least three fifths of the original
mass, with at most one surviving opposite partner at each incidence. -/
theorem exists_local_opposite_partner_sublists_of_reciprocal_selection {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (selection :
      let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
      let mate := residualIncidenceMate two compatible
      let graph := residualIncidenceGraph rows marked
      ∃ kept : Finset (ResidualRowIncidence rows marked),
        3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
        ∀ d e : graph.Dart, d.fst = e.fst →
          d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
          (mate d).fst ∈ kept → (mate d).snd ∈ kept →
          (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) := by
  obtain ⟨kept, sub, markedKept, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_reciprocal_selection_with_loss
      rows simple free marked compatible 0 (by simpa using selection)
  exact ⟨kept, sub, markedKept, unique, by omega⟩

/-- Use the reciprocal masks when every residual row has maximum degree two. -/
theorem exists_local_opposite_partner_sublists_of_degree_two_rows {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (small : ∀ i v, (unmarkedRowOppositeGraph rows marked i).degree v ≤ 2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple free marked compatible
    (residualIncidences_exist_large_reciprocal_degree_one_selection free compatible small)

/-- A three-fifths sublist repair gives all four caps at the original
budgets. The standard low-mass case uses the direct fallback. -/
theorem regularization_list_frozen_half_five_of_large_partner_sublists {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok b _ => (allowed ok).false b,by omega,upper,caps⟩
  · obtain ⟨kept,sub,unique,large⟩ := repair
    have upper : (∑ i, (kept i).length) ≤ M :=
      sum_le_sum (fun i _ => (sub i).length_le)
    have denseVertices : 8*n ≤ M := by
      exact (Nat.mul_le_mul_left 8 (le_max_left n p)).trans (by omega)
    have denseRows : 8*p ≤ M := by
      exact (Nat.mul_le_mul_left 8 (le_max_right n p)).trans (by omega)
    exact regularization_list_frozen_half_five_of_dense_local_partner_mass kept
      (fun i => (sub i).nodup (simple i))
      (localOrderAdmissible_of_sublist (half := true) (k := 5) simple sub free)
      unique hn hp denseVertices denseRows large upper

/-- Residual row graphs of maximum degree two permit frozen half-five
cleaning including when there are residual seven-cycles. -/
theorem regularization_list_frozen_half_five_of_degree_two_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (degree : ∀ i v, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept,sub,_,unique,large⟩ :=
    exists_local_opposite_partner_sublists_of_degree_two_rows rows simple four mate matched degree
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept,sub,unique,large⟩ hn hp dense long

open scoped Classical in
/-- The degree-two row criterion for literal distinct nonempty systems. -/
theorem regularization_literal_frozen_half_five_of_degree_two_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (degree : ∀ i v, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_degree_two_rows
        rows (fun i => (valid i).2) free mate matched degree hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
