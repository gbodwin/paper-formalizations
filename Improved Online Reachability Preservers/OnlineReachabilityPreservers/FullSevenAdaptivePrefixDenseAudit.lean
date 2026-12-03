import OnlineReachabilityPreservers.FullSevenAdaptivePrefix
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.FullSevenMirrorMiddle
import OnlineReachabilityPreservers.HighGirthJointIncidenceCover
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! A dense family separating the per-block prefix rule from regularization. -/

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem localPathBlock_one_of_length128 {V : Type*} [LinearOrder V]
    {row : List V} (simple : row.Nodup) (length : row.length = 128) :
    localPathBlock row 67 1 = row.drop 67 := by
  unfold localPathBlock
  conv_lhs => arg 2; rw [← List.take_append_drop 67 row]
  rw [List.filter_append]
  have early : (row.take 67).filter (fun v => decide (row.idxOf v / 67 = 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v on
    have small := (List.mem_take_iff_idxOf_lt (List.mem_of_mem_take on)).mp on
    simp [Nat.div_eq_of_lt small]
  have late : (row.drop 67).filter (fun v => decide (row.idxOf v / 67 = 1)) = row.drop 67 := by
    apply List.filter_eq_self.mpr
    intro v on
    obtain ⟨i, fit, eq⟩ := List.mem_drop_iff_getElem.mp on
    have rank := simple.idxOf_getElem (67+i) (by omega)
    rw [eq] at rank
    simp only [decide_eq_true_eq,rank]
    omega
  rw [early,late,List.nil_append]

private theorem reversedLength128_charge {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V]
    [Fintype V] {paths : I → List V} {i q : I} (apart : i ≠ q) (same : paths q = (paths i).reverse)
    (simple : (paths i).Nodup) (length : (paths i).length = 128) :
    ∃ j : ListBlockIndex paths 67, j.fst = i ∧
      61 ≤ jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j := by
  have indices : blockCount (paths i).toFinset 67 = 2 := by
    rw [blockCount,List.toFinset_card_of_nodup simple,length]
  have oppSimple : (paths q).Nodup := same ▸ List.nodup_reverse.mpr simple
  have oppLength : (paths q).length = 128 := by rw [same,List.length_reverse,length]
  have oppIndices : blockCount (paths q).toFinset 67 = 2 := by
    rw [blockCount,List.toFinset_card_of_nodup oppSimple,oppLength]
  let j : ListBlockIndex paths 67 := ⟨i,⟨1,by rw [indices]; decide⟩⟩
  let k : ListBlockIndex paths 67 := ⟨i,⟨0,by rw [indices]; decide⟩⟩
  let a : ListBlockIndex paths 67 := ⟨q,⟨0,by rw [oppIndices]; decide⟩⟩
  let x : V := (paths i)[127]'(by omega)
  let y : V := (paths i)[66]'(by omega)
  have xOn : x ∈ paths i := List.getElem_mem _
  have yOn : y ∈ paths i := List.getElem_mem _
  have xRank : (paths i).idxOf x = 127 := simple.idxOf_getElem 127 _
  have yRank : (paths i).idxOf y = 66 := simple.idxOf_getElem 66 _
  have lateX : x ∈ splitListPaths paths 67 j := mem_localPathBlock.mpr ⟨xOn,by rw [xRank]⟩
  have earlyY : y ∈ splitListPaths paths 67 k := mem_localPathBlock.mpr ⟨yOn,by rw [yRank]⟩
  have oppX : x ∈ paths q := by simpa [same] using xOn
  have oppY : y ∈ paths q := by simpa [same] using yOn
  have oppXRank : (paths q).idxOf x = 0 := by rw [same,list_idxOf_reverse_of_nodup simple xOn,length,xRank]
  have oppYRank : (paths q).idxOf y = 61 := by rw [same,list_idxOf_reverse_of_nodup simple yOn,length,yRank]
  have oppBefore : Before (splitListPaths paths 67) a x y := by
    have onX : x ∈ splitListPaths paths 67 a := mem_localPathBlock.mpr ⟨oppX,by rw [oppXRank]⟩
    have onY : y ∈ splitListPaths paths 67 a := mem_localPathBlock.mpr ⟨oppY,by rw [oppYRank]⟩
    refine ⟨onX,onY,?_⟩
    by_contra! reverse
    rcases lt_or_eq_of_le reverse with less | eq
    · have back := listBefore_of_sublist (paths := fun b : ListBlockIndex paths 67 => paths b.fst)
        oppSimple List.filter_sublist (show Before (splitListPaths paths 67) a y x from ⟨onY,onX,less⟩)
      have bad := back.2.2
      change (paths q).idxOf y < (paths q).idxOf x at bad
      omega
    · have sameXY := (List.idxOf_inj onY).mp eq
      rw [sameXY,oppXRank] at oppYRank
      omega
  have start : (j,x) ∈ crossedOppositeStarts paths (splitListPaths paths 67) Sigma.fst := by
    refine mem_crossedOppositeStarts.mpr ⟨lateX,k,a,y,?_,rfl,apart,earlyY,⟨yOn,xOn,by change (paths i).idxOf y < (paths i).idxOf x; omega⟩,oppBefore⟩
    intro eq
    have bad := congrArg (fun b : ListBlockIndex paths 67 => b.snd.val) eq
    change 1 = 0 at bad
    omega
  have rankX : (splitListPaths paths 67 j).idxOf x = 60 := by
    change (localPathBlock (paths i) 67 1).idxOf x = 60
    rw [localPathBlock_one_of_length128 simple length]
    have h : 60 < ((paths i).drop 67).length := by simp [length]
    have point : ((paths i).drop 67)[60] = x := by rw [List.getElem_drop]
    rw [← point]
    exact (show ((paths i).drop 67).Nodup from simple.drop).idxOf_getElem 60 h
  have required := (jointExtensionPrefixLength_le_iff paths (splitListPaths paths 67) Sigma.fst j _).mp le_rfl
  exact ⟨j,rfl,by have bound := required.1 x start; omega⟩


private def opposingTemplate : Fin 2 → List (Fin 128) :=
  fun t => if t = 0 then List.finRange 128 else (List.finRange 128).reverse

private theorem opposingTemplate_simple (t : Fin 2) : (opposingTemplate t).Nodup := by
  simp only [opposingTemplate]
  split
  · exact List.nodup_finRange _
  · exact List.nodup_reverse.mpr (List.nodup_finRange _)

private theorem opposingTemplate_full (cutoff : ℕ) : BridgeFree (Before opposingTemplate) cutoff := by
  intro d _
  refine ⟨fun bridge => ?_⟩
  by_cases small : d = 0
  · subst d
    let x := bridge.vertex 0
    let y := bridge.vertex 1
    have diff := bridge.river_ne_arc 0
    have disagree :
        Before opposingTemplate 0 x y → Before opposingTemplate 1 x y → False := by
      intro front back
      let row := List.finRange 128
      have forward : row.idxOf x < row.idxOf y := front.2.2
      have xOn : x ∈ row := front.1
      have yOn : y ∈ row := front.2.1
      have backward : row.reverse.idxOf x < row.reverse.idxOf y := back.2.2
      rw [list_idxOf_reverse_of_nodup (List.nodup_finRange _) xOn,list_idxOf_reverse_of_nodup (List.nodup_finRange _) yOn] at backward
      have xFit := List.idxOf_lt_length_of_mem xOn
      have yFit := List.idxOf_lt_length_of_mem yOn
      change row.length - 1 - row.idxOf x < row.length - 1 - row.idxOf y at backward
      omega
    have use (i j : Fin 2) (apart : i ≠ j)
        (a : Before opposingTemplate i x y) (b : Before opposingTemplate j x y) : False := by
      fin_cases i <;> fin_cases j
      · exact apart rfl
      · exact disagree a b
      · exact disagree b a
      · exact apart rfl
    exact use _ _ diff bridge.riverStep (bridge.arcStep 0)
  · let next : Fin (d+1) := ⟨1,by omega⟩
    have apart : bridge.arc 0 ≠ bridge.arc next := by
      intro eq
      have same := congrArg Fin.val (bridge.distinctArcs eq)
      change 0 = 1 at same
      omega
    have first := bridge.river_ne_arc 0
    have last := bridge.river_ne_arc next
    have few (a b c : Fin 2) : a ≠ b → a ≠ c → b ≠ c → False := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    exact few _ _ _ first last apart


/-- At the original width, dense full-seven-free inputs can require more
than one third of their mass under the fixed adaptive prefix rule.
Erasing just the mirrored overlap pays the alternative first-stage
charge and leaves no second-stage charge in the same family. -/
theorem exists_dense_full_seven_with_mirror_middle_repair :
    ∃ N : ℕ, 0 < N ∧ ∃ paths : Fin (N*2+14*N) → List (Fin (N+14*N)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) 7 ∧
      (∑ i, (paths i).length) = 270*N ∧
      8*max (N+14*N) (N*2+14*N) < (∑ i, (paths i).length) ∧
      4*(∑ i, (paths i).length)/(N*2+14*N) = 67 ∧
      (∑ j, jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j) ≥ 122*N ∧
      (∑ i, (paths i).length)/3 <
        ∑ j, jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j ∧
      (∃ deleted : Finset (ListBlockIndex paths 67 × Fin (N+14*N)),
        deleted.card ≤ 6*N ∧
        CrossedOppositeIncidenceCover paths (splitListPaths paths 67) Sigma.fst deleted ∧
        groupedExtensionCharge paths (erasePieceIncidences (splitListPaths paths 67) deleted)
          Sigma.fst Sigma.fst = 0) ∧
      ∃ clean : Fin N → List (Fin N), Function.Injective clean ∧
        (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
        (∑ i, (clean i).length) = 64*N ∧ frozenListCaps (N+14*N) (N*2+14*N) (270*N) clean := by
  classical
  obtain ⟨N,positive,_,base,_,valid,free,length,_,girth,prefixRegular⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes 128 7 (by decide)
  let embed (i : Fin N) : Fin 128 ↪ Fin N := {
    toFun := fun a => (base i)[a.val]'(by rw [length]; exact a.isLt)
    inj' := fun a b eq => Fin.ext ((valid i).2.getElem_inj_iff.mp eq) }
  have present (i : Fin N) (a : Fin 128) : embed i a ∈ base i := List.getElem_mem _
  have listed (i : Fin N) : (List.finRange 128).map (embed i) = base i := by
    apply List.ext_getElem
    · simp [length]
    · intro k left right
      simp [embed]
      rfl
  let paired := supportTemplateRows opposingTemplate embed
  let index : Fin N × Fin 2 ≃ Fin (N*2) := finProdFinEquiv
  have atForward (i : Fin N) : paired (index (i,0)) = base i := by
    change (opposingTemplate (index.symm (index (i,0))).2).map (embed (index.symm (index (i,0))).1) = _
    rw [index.symm_apply_apply]
    exact listed i
  have atReverse (i : Fin N) : paired (index (i,1)) = (base i).reverse := by
    change (opposingTemplate (index.symm (index (i,1))).2).map (embed (index.symm (index (i,1))).1) = _
    rw [index.symm_apply_apply]
    change (List.finRange 128).reverse.map (embed i) = _
    rw [List.map_reverse,listed]
  have shortGirth : (4:ℕ∞) < (pathIncidenceGraph base).egirth := (by decide : (4:ℕ∞) ≤ 18).trans_lt girth
  have fullPaired : BridgeFree (Before paired) 7 :=
    supportTemplateRows_fullFree opposingTemplate embed base opposingTemplate_simple
      (opposingTemplate_full 7) present ((by decide : (14:ℕ∞) ≤ 18).trans_lt girth)
  have orientation (t : Fin 2) : t = 0 ∨ t = 1 := by
    have rank : t.val = 0 ∨ t.val = 1 := by omega
    exact rank.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  have sameSupport (i : Fin N) (t : Fin 2) (x : Fin N) :
      x ∈ paired (index (i,t)) ↔ x ∈ base i := by
    rcases orientation t with rfl | rfl
    · rw [atForward]
    · rw [atReverse,List.mem_reverse]
  have lengthPaired (u : Fin (N*2)) : (paired u).length = 128 := by
    obtain ⟨⟨i,t⟩,rfl⟩ := index.surjective u
    rcases orientation t with rfl | rfl
    · rw [atForward,length]
    · rw [atReverse,List.length_reverse,length]
  have validPaired (u : Fin (N*2)) : paired u ≠ [] ∧ (paired u).Nodup := by
    refine ⟨List.length_pos_iff.mp (by rw [lengthPaired]; decide),?_⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := index.surjective u
    rcases orientation t with rfl | rfl
    · rw [atForward]; exact (valid i).2
    · rw [atReverse]; exact List.nodup_reverse.mpr (valid i).2
  have orientations (i : Fin N) : base i ≠ (base i).reverse := by
    intro eq
    let x : Fin N := (base i)[0]'(by rw [length]; decide)
    have on : x ∈ base i := List.getElem_mem _
    have rank : (base i).idxOf x = 0 := (valid i).2.idxOf_getElem 0 _
    have opposite : (base i).reverse.idxOf x = 127 := by rw [list_idxOf_reverse_of_nodup (valid i).2 on,length,rank]
    simp [← eq,rank] at opposite
  have distinctPaired : Function.Injective paired := by
    intro u v eq
    obtain ⟨⟨i,t⟩,rfl⟩ := index.surjective u
    obtain ⟨⟨j,s⟩,rfl⟩ := index.surjective v
    have same : i = j := by
      by_contra apart
      have both (a : Fin 128) : embed i a ∈ base j :=
        (sameSupport j s _).mp (eq ▸ (sameSupport i t _).mpr (present i a))
      have equal := pathIncidenceGraph_unique_intersections_of_egirth shortGirth apart
        (present i 0) (both 0) (present i 1) (both 1)
      exact (by decide : (0 : Fin 128) ≠ 1) ((embed i).injective equal)
    subst j
    rcases orientation t with rfl | rfl <;> rcases orientation s with rfl | rfl
    · rfl
    · exact (orientations i ((atForward i).symm.trans (eq.trans (atReverse i)))).elim
    · exact (orientations i ((atForward i).symm.trans (eq.symm.trans (atReverse i)))).elim
    · rfl
  let pads := fun u : Fin (14*N) => [u]
  have padsFree : BridgeFree (Before pads) 7 := by
    intro d _
    refine ⟨fun bridge => ?_⟩
    have bad := bridge.riverStep.2.2
    unfold pads at bad
    have left : bridge.vertex 0 = bridge.river := List.mem_singleton.mp bridge.riverStep.1
    have right : bridge.vertex (Fin.last (d+1)) = bridge.river := List.mem_singleton.mp bridge.riverStep.2.1
    rw [show bridge.vertex 0 = bridge.vertex (Fin.last (d+1)) from left.trans right.symm] at bad
    exact (lt_irrefl _) bad
  let paths := finSumListRows paired pads
  obtain ⟨distinct,well,full,mass⟩ := finSumListRows_full paired pads
    distinctPaired (by intro a b same; simpa [pads] using same) validPaired
    (by intro u; simp [pads]) fullPaired padsFree
  change (∑ i, (paths i).length) = _ at mass
  simp only [lengthPaired,pads,List.length_singleton,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at mass
  change (∑ i, (paths i).length) = N*2*128+14*N at mass
  have exactMass : (∑ i, (paths i).length) = 270*N := mass.trans (by omega)
  have dense : 8*max (N+14*N) (N*2+14*N) < (∑ i, (paths i).length) := by
    rw [exactMass,max_eq_right (by omega)]
    omega
  have width : 4*(∑ i, (paths i).length)/(N*2+14*N) = 67 := by
    rw [exactMass,show 4*(270*N) = 1080*N by omega,show N*2+14*N=16*N by omega,
      Nat.mul_div_mul_right _ _ positive]
  let liftRow : Fin (N*2) ↪ Fin (N*2+14*N) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ eq => Sum.inl_injective (finSumFinEquiv.injective eq)⟩
  let liftVertex : Fin N → Fin (N+14*N) := fun v => finSumFinEquiv (Sum.inl v)
  have mapRow (u : Fin (N*2)) : paths (liftRow u) = (paired u).map liftVertex := by
    simp [paths,finSumListRows,liftRow, liftVertex, List.map_map,sumListRows,Function.comp_def]
  have long (u : Fin (N*2)) : (paths (liftRow u)).length = 128 := by rw [mapRow,List.length_map,lengthPaired]
  have charge : 122*N ≤ ∑ j, jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j := by
    have reversePair (u : Fin (N*2)) :
        ∃ v : Fin (N*2), u ≠ v ∧ paths (liftRow v) = (paths (liftRow u)).reverse := by
      obtain ⟨⟨i,t⟩,rfl⟩ := index.surjective u
      rcases orientation t with rfl | rfl
      · refine ⟨index (i,1),fun eq => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (index.injective eq)),?_⟩
        rw [mapRow,mapRow,atReverse,atForward,List.map_reverse]
      · refine ⟨index (i,0),fun eq => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd (index.injective eq)),?_⟩
        rw [mapRow,mapRow,atReverse,atForward,List.map_reverse,List.reverse_reverse]
    have select (u : Fin (N*2)) : ∃ j : ListBlockIndex paths 67, j.fst = liftRow u ∧
        61 ≤ jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j := by
      obtain ⟨v,apart,opposite⟩ := reversePair u
      exact reversedLength128_charge (fun h => apart (liftRow.injective h)) opposite (well _).2 (long u)
    let chosen (u : Fin (N*2)) := (select u).choose
    have injective : Function.Injective chosen := by
      intro u v eq
      exact liftRow.injective (((select u).choose_spec.1).symm.trans
        ((congrArg Sigma.fst eq).trans (select v).choose_spec.1))
    have charged := sum_le_sum_of_injOn (s := (univ : Finset (Fin (N*2)))) (t := univ)
      (f := fun _ => 61) (g := jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst)
      chosen injective.injOn (by simp) (fun u _ => (select u).choose_spec.2) (fun _ _ _ => Nat.zero_le _)
    simpa [sum_const,nsmul_eq_mul,mul_assoc,Nat.mul_comm 122 N] using charged
  let owner (u : Fin (N*2)) := (index.symm u).1
  have owns {u : Fin (N*2)} {x : Fin N} (on : x ∈ paired u) : x ∈ base (owner u) := by
    obtain ⟨⟨i,t⟩,rfl⟩ := index.surjective u
    simpa only [owner,index.symm_apply_apply] using (sameSupport i t x).mp on
  have pairedNoCycle : IsEmpty (DirectedRowTriangle paired) := by
    refine ⟨fun cycle => ?_⟩
    have ownersEq := cycle.owners_eq_of_egirth owner (fun {_ _} h => owns h)
      ((by decide : (6:ℕ∞) ≤ 18).trans_lt girth)
    let slot (i : Fin 3) := (index.symm (cycle.row i)).2
    have slotInj : Function.Injective slot := by
      intro i j eq
      apply cycle.distinctRows
      apply index.symm.injective
      exact Prod.ext ((ownersEq i).trans (ownersEq j).symm) eq
    have few := Fintype.card_le_of_injective slot slotInj
    simp at few
  have coreRow {i x y} (step : Before paths i x y) : ∃ u, i = liftRow u := by
    obtain ⟨tag,rfl⟩ := (finSumFinEquiv (m := N*2) (n := 14*N)).surjective i
    rcases tag with u | u
    · exact ⟨u,rfl⟩
    · have singleton : paths (finSumFinEquiv (Sum.inr u)) = [finSumFinEquiv (Sum.inr u)] := by
        simp [paths,finSumListRows,pads,sumListRows]
      exact (listBefore_ne step ((List.mem_singleton.mp (singleton ▸ step.1)).trans
        (List.mem_singleton.mp (singleton ▸ step.2.1)).symm)).elim
  have liftVertexInj : Function.Injective liftVertex :=
    fun _ _ eq => Sum.inl_injective (finSumFinEquiv.injective eq)
  let _ : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  let project := Function.invFun liftVertex
  have inverse (v : Fin N) : project (liftVertex v) = v :=
    Function.leftInverse_invFun liftVertexInj v
  have recovered (u : Fin (N*2)) : (paths (liftRow u)).map project = paired u := by
    rw [mapRow,List.map_map,show project ∘ liftVertex = id from funext inverse,List.map_id_fun]
    rfl
  have decodeStep {u x y} (step : Before paths (liftRow u) x y) :
      Before paired u (project x) (project y) := by
    simpa only [SourceAudit.BeforeIn,recovered] using listBefore_map project
      ((recovered u).symm ▸ (validPaired u).2) step
  have noCycle : IsEmpty (DirectedRowTriangle paths) := by
    refine ⟨fun cycle => ?_⟩
    let decoded (i : Fin 3) := (coreRow (cycle.step i)).choose
    have recoveredRow (i : Fin 3) : cycle.row i = liftRow (decoded i) :=
      (coreRow (cycle.step i)).choose_spec
    have decodedInj : Function.Injective decoded :=
      fun i j eq => cycle.distinctRows ((recoveredRow i).trans
        ((congrArg liftRow eq).trans (recoveredRow j).symm))
    exact pairedNoCycle.false ⟨decoded,decodedInj,project ∘ cycle.vertex,fun i =>
      decodeStep (show Before paths (liftRow (decoded i)) (cycle.vertex i) (cycle.vertex (i+1)) from
        recoveredRow i ▸ cycle.step i)⟩
  let firstOf (i : Fin N) : Fin (N*2+14*N) := liftRow (index (i,0))
  have firstOfInj : Function.Injective firstOf := fun _ _ eq =>
    congrArg Prod.fst (index.injective (liftRow.injective eq))
  let selected := (univ : Finset (Fin N)).image firstOf
  have selectedCard : selected.card = N := by
    simp [selected,card_image_of_injective _ firstOfInj]
  have sameLength : ∀ i ∈ selected, (paths i).length = 128 := by
    intro i on
    obtain ⟨u,_,rfl⟩ := mem_image.mp on
    exact long (index (u,0))
  have mirrors ⦃i q x y⦄ (apart : i ≠ q) (forward : Before paths i y x) (back : Before paths q x y) :
      paths q = (paths i).reverse ∧ (paths i).length ≤ 2*67 ∧ (i ∈ selected ∨ q ∈ selected) := by
    obtain ⟨u,rfl⟩ := coreRow forward
    obtain ⟨v,rfl⟩ := coreRow back
    obtain ⟨⟨a,t⟩,rfl⟩ := index.surjective u
    obtain ⟨⟨b,s⟩,rfl⟩ := index.surjective v
    have left := decodeStep forward
    have right := decodeStep back
    have same : a = b := by
      by_contra diff
      have equal := pathIncidenceGraph_unique_intersections_of_egirth shortGirth diff
        ((sameSupport a t _).mp left.1) ((sameSupport b s _).mp right.2.1)
        ((sameSupport a t _).mp left.2.1) ((sameSupport b s _).mp right.1)
      exact listBefore_ne left equal
    subst b
    have firstChosen : firstOf a ∈ selected := mem_image_of_mem _ (mem_univ _)
    refine ⟨?_,by rw [long]; decide,?_⟩ <;>
      rcases orientation t with rfl | rfl <;> rcases orientation s with rfl | rfl
    · exact (apart rfl).elim
    · rw [mapRow,mapRow,atForward,atReverse,List.map_reverse]
    · rw [mapRow,mapRow,atForward,atReverse,List.map_reverse,List.reverse_reverse]
    · exact (apart rfl).elim
    · exact (apart rfl).elim
    · exact Or.inl firstChosen
    · exact Or.inr firstChosen
    · exact (apart rfl).elim
  let deleted := mirrorMiddleMask paths 67 selected
  have middleCover := crossedOppositeIncidenceCover_of_mirror_middle paths (fun i => (well i).2)
    (by decide : 0 < 67) selected (fun {_ _ _ _} h f b => mirrors h f b)
  have smallMask : deleted.card ≤ 6*N := by
    simpa [selectedCard,Nat.mul_comm] using mirrorMiddleMask_card_le paths 67 128 selected sameLength
  let kept := erasePieceIncidences (splitListPaths paths 67) deleted
  have noPairs : extendibleCrossingPairs paths kept Sigma.fst = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ pair
    simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at pair
    obtain ⟨_,_,back,_,_,a,c,z,aOther,cOther,diff,first,last⟩ := pair
    have originalStep {b u v} (step : Before kept b u v) : Before paths b.fst u v :=
      splitPath_step (fun i => (well i).2) (listBefore_of_sublist
        (List.filter_sublist.nodup (well b.fst).2) (erasePieceIncidences_sublist _ _ _) step)
    exact noCycle.false (DirectedRowTriangle.ofSteps diff aOther.symm cOther.symm
      (originalStep first) (originalStep last) back)
  have noCharge : groupedExtensionCharge paths kept Sigma.fst Sigma.fst = 0 := by
    simp [groupedExtensionCharge,noPairs,extensionPrefixLength,extensionSuffixLength]
  refine ⟨N,positive,paths,distinct,well,full,exactMass,dense,width,charge,?_,⟨deleted,smallMask,middleCover,noCharge⟩,?_⟩
  · exact (show (∑ i, (paths i).length)/3 < 122*N by rw [exactMass]; omega).trans_le charge
  · let clean := fun i => (base i).take 64
    have cleanLength (i : Fin N) : (clean i).length = 64 := by simp [clean,length]
    have cleanValid (i : Fin N) : clean i ≠ [] ∧ (clean i).Nodup :=
      ⟨List.length_pos_iff.mp (by rw [cleanLength]; decide), (valid i).2.take⟩
    have cleanFull : BridgeFree (Before clean) 7 := by
      intro d bound
      refine ⟨fun bridge => (free bound).false (bridge.mapPaths id Function.injective_id ?_)⟩
      intro i _ _ step
      exact listBefore_of_sublist (valid i).2 (List.take_sublist _ _) step
    have cleanInj : Function.Injective clean := by
      intro i j eq
      by_contra apart
      have on (a : Fin 128) (small : a.val < 64) : embed i a ∈ clean i := by
        apply (List.mem_take_iff_idxOf_lt (present i a)).mpr
        exact ((valid i).2.idxOf_getElem a.val _).trans_lt small
      have common (a : Fin 128) (small : a.val < 64) : embed i a ∈ base j :=
        List.mem_of_mem_take (show embed i a ∈ clean j from eq ▸ on a small)
      have equal := pathIncidenceGraph_unique_intersections_of_egirth shortGirth apart
        (present i 0) (common 0 (by decide)) (present i 1) (common 1 (by decide))
      exact (by decide : (0 : Fin 128) ≠ 1) ((embed i).injective equal)
    refine ⟨clean,cleanInj,cleanValid,cleanFull,?_,?_⟩
    · simp [cleanLength,sum_const]
      omega
    · have np : (0:ℝ) < (N:ℝ) := by exact_mod_cast positive
      constructor
      · intro v
        rw [show (occurrences (fun i => (clean i).toFinset) v).card = 64 from prefixRegular 64 (by decide) v]
        push_cast
        constructor
        · apply (div_le_iff₀ (by positivity)).2
          linarith
        · apply (le_div_iff₀ (by positivity)).2
          linarith
      · intro i
        rw [cleanLength]
        push_cast
        constructor
        · apply (div_le_iff₀ (by positivity)).2
          linarith
        · apply (le_div_iff₀ (by positivity)).2
          linarith

/-- At the original width, dense full-seven-free inputs can require more
than one third of their mass under the fixed adaptive prefix rule. They
still have distinct nonempty witnesses within the original caps. -/
theorem exists_dense_full_seven_exceeding_adaptive_prefix_budget :
    ∃ N : ℕ, 0 < N ∧ ∃ paths : Fin (N*2+14*N) → List (Fin (N+14*N)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) 7 ∧
      (∑ i, (paths i).length) = 270*N ∧
      8*max (N+14*N) (N*2+14*N) < (∑ i, (paths i).length) ∧
      4*(∑ i, (paths i).length)/(N*2+14*N) = 67 ∧
      (∑ j, jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j) ≥ 122*N ∧
      (∑ i, (paths i).length)/3 <
        ∑ j, jointExtensionPrefixLength paths (splitListPaths paths 67) Sigma.fst j ∧
      ∃ clean : Fin N → List (Fin N), Function.Injective clean ∧
        (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
        (∑ i, (clean i).length) = 64*N ∧ frozenListCaps (N+14*N) (N*2+14*N) (270*N) clean := by
  obtain ⟨N,positive,paths,distinct,valid,free,mass,dense,width,charge,tooCostly,_,clean⟩ :=
    exists_dense_full_seven_with_mirror_middle_repair
  exact ⟨N,positive,paths,distinct,valid,free,mass,dense,width,charge,tooCostly,clean⟩

end OnlineReachabilityPreservers
