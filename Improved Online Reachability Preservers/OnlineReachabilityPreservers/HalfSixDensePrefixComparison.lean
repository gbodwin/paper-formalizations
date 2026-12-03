import OnlineReachabilityPreservers.BiregularBridgeFreePaths
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.OppositePruningGain
import OnlineReachabilityPreservers.HalfSixShortTriangleOutput
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Compare the cost of two interval repairs on dense half-six-free input. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => BeforeIn

private abbrev PrefixRole := Fin 10 ⊕ (Fin 5 × Fin 19)

private def prefixPadding (i : Fin 5) : List PrefixRole :=
  ((List.finRange 19).take (22-(prefixIntervalExample i).length)).map (fun j => .inr (i,j))

private def densePrefixTemplate (i : Fin 5) : List PrefixRole :=
  (prefixIntervalExample i).map Sum.inl ++ prefixPadding i

private theorem densePrefixTemplate_length (i : Fin 5) : (densePrefixTemplate i).length = 22 := by
  have short : 22-(prefixIntervalExample i).length ≤ 19 := by revert i; decide
  have fit : (prefixIntervalExample i).length ≤ 22 := by revert i; decide
  simp [densePrefixTemplate,prefixPadding,Nat.min_eq_left short]
  omega

private theorem prefixPadding_has_no_core (i : Fin 5) (x : Fin 10) : Sum.inl x ∉ prefixPadding i := by
  simp only [prefixPadding,List.mem_map,Sum.inr_ne_inl,and_false,exists_false,not_false_eq_true]

private theorem densePrefixTemplate_inl {i : Fin 5} {x : Fin 10} :
    Sum.inl x ∈ densePrefixTemplate i ↔ x ∈ prefixIntervalExample i := by
  simp [densePrefixTemplate,prefixPadding_has_no_core]

private theorem densePrefixTemplate_private {i : Fin 5} {x : Fin 5 × Fin 19}
    (on : Sum.inr x ∈ densePrefixTemplate i) : x.1 = i := by
  rcases List.mem_append.mp on with left | right
  · obtain ⟨_,_,bad⟩ := List.mem_map.mp left
    cases bad
  · obtain ⟨_,_,equal⟩ := List.mem_map.mp right
    exact (congrArg Prod.fst (Sum.inr.inj equal)).symm

private theorem densePrefixTemplate_simple (i : Fin 5) : (densePrefixTemplate i).Nodup := by
  have coreSimple : ∀ j, (prefixIntervalExample j).Nodup := by decide
  refine (List.nodup_append'.mpr ⟨(coreSimple i).map Sum.inl_injective,?_,?_⟩)
  · exact List.Nodup.map (fun _ _ equal => congrArg Prod.snd (Sum.inr.inj equal)) ((List.nodup_finRange _).take)
  · intro v core tail
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp core
    exact prefixPadding_has_no_core i x tail

private theorem densePrefixTemplate_before {i : Fin 5} {x y : Fin 10} :
    Before densePrefixTemplate i (.inl x) (.inl y) ↔ Before prefixIntervalExample i x y := by
  let _ : BEq PrefixRole := instBEqOfDecidableEq
  let head (j : Fin 5) : List PrefixRole := (prefixIntervalExample j).map Sum.inl
  have undo (j : Fin 5) : (head j).map (Sum.elim id (fun _ => 0)) = prefixIntervalExample j := by
    simp [head,List.map_map]
  have coreSimple : ∀ j, (prefixIntervalExample j).Nodup := by decide
  constructor
  · intro step
    have left : Sum.inl x ∈ head i := List.mem_map_of_mem (densePrefixTemplate_inl.mp step.1)
    have right : Sum.inl y ∈ head i := List.mem_map_of_mem (densePrefixTemplate_inl.mp step.2.1)
    have back : Before head i (.inl x) (.inl y) := by
      refine ⟨left,right,?_⟩
      have ranked := step.2.2
      change ((head i ++ prefixPadding i).idxOf (.inl x)) < ((head i ++ prefixPadding i).idxOf (.inl y)) at ranked
      rwa [List.idxOf_append_of_mem left,List.idxOf_append_of_mem right] at ranked
    simpa only [BeforeIn,undo,Sum.elim_inl,id_eq] using
      listBefore_map (Sum.elim id (fun _ => 0)) ((undo i).symm ▸ coreSimple i) back
  · intro step
    have forward : Before head i (.inl x) (.inl y) :=
      listBefore_map Sum.inl ((coreSimple i).map Sum.inl_injective) step
    refine ⟨densePrefixTemplate_inl.mpr step.1,densePrefixTemplate_inl.mpr step.2.1,?_⟩
    change ((head i ++ prefixPadding i).idxOf (.inl x)) < ((head i ++ prefixPadding i).idxOf (.inl y))
    rw [List.idxOf_append_of_mem forward.1,List.idxOf_append_of_mem forward.2.1]
    exact forward.2.2

private theorem densePrefixTemplate_halfFree (cutoff : ℕ) : HalfBridgeFree (Before densePrefixTemplate) cutoff := by
  intro d short b earlier
  have corner (i : Fin (d+2)) : ∃ x, b.vertex i = Sum.inl x := by
    cases eq : b.vertex i with
    | inl x => exact ⟨x,rfl⟩
    | inr x =>
      obtain ⟨a,c,apart,onA,onC⟩ := bridgeCorner_twoPaths b i
      exact (apart ((densePrefixTemplate_private (eq ▸ onA)).symm.trans
        (densePrefixTemplate_private (eq ▸ onC)))).elim
  let v (i : Fin (d+2)) := Classical.choose (corner i)
  have same (i : Fin (d+2)) : b.vertex i=Sum.inl (v i) := Classical.choose_spec (corner i)
  have step {i j : Fin (d+2)} {a : Fin 5} (h : Before densePrefixTemplate a (b.vertex i) (b.vertex j)) :
      Before prefixIntervalExample a (v i) (v j) := by
    apply densePrefixTemplate_before.mp
    simpa only [same] using h
  exact prefixIntervalExample_halfFree cutoff short
    ⟨v,b.arc,b.river,fun i j eq => b.distinctVertices ((same i).trans (eq ▸ (same j).symm)),
      b.distinctArcs,b.river_ne_arc,step b.riverStep,fun i => step (b.arcStep i)⟩ earlier

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 1024 in
private theorem densePrefixTemplate_unique {a b : Fin 5} {x y : PrefixRole} (apart : a ≠ b)
    (xa : x ∈ densePrefixTemplate a) (xb : x ∈ densePrefixTemplate b)
    (ya : y ∈ densePrefixTemplate a) (yb : y ∈ densePrefixTemplate b) : x = y := by
  have uniqueCore : ∀ (i j : Fin 5) (u v : Fin 10), i≠j →
      u∈prefixIntervalExample i → u∈prefixIntervalExample j →
      v∈prefixIntervalExample i → v∈prefixIntervalExample j → u=v := by decide +kernel
  cases x with
  | inr z => exact (apart ((densePrefixTemplate_private xa).symm.trans (densePrefixTemplate_private xb))).elim
  | inl u =>
    cases y with
    | inr z => exact (apart ((densePrefixTemplate_private ya).symm.trans (densePrefixTemplate_private yb))).elim
    | inl v => exact congrArg Sum.inl (uniqueCore a b u v apart (densePrefixTemplate_inl.mp xa)
        (densePrefixTemplate_inl.mp xb) (densePrefixTemplate_inl.mp ya) (densePrefixTemplate_inl.mp yb))

private def densePrefixWidth (i : Fin 5) : ℕ := if i = 2 then 3 else 22

private def densePrefixKept (i : Fin 5) : List PrefixRole := (densePrefixTemplate i).take (densePrefixWidth i)

private def prefixRoleRank : PrefixRole → ℕ
  | .inl x => ![3,2,4,0,5,1,6,7,8,9] x
  | .inr x => 10+x.2.val

private theorem densePrefixKept_ordered (i : Fin 5) :
    (densePrefixKept i).Pairwise (fun x y => prefixRoleRank x < prefixRoleRank y) := by
  by_cases changed : i = 2
  · subst i
    decide
  · have untouched : densePrefixKept i = densePrefixTemplate i := by
      unfold densePrefixKept densePrefixWidth
      rw [ite_eq_right changed]
      exact List.take_of_length_le (densePrefixTemplate_length i).le
    rw [untouched,densePrefixTemplate,List.pairwise_append]
    have orderedHead : ∀ j : Fin 5, j≠2 →
        ((prefixIntervalExample j).map (Sum.inl : Fin 10 → PrefixRole)).Pairwise
          (fun x y => prefixRoleRank x < prefixRoleRank y) := by decide
    refine ⟨orderedHead i changed,?_,?_⟩
    · unfold prefixPadding
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange _).take.imp (fun less => Nat.add_lt_add_left less _)
    · intro x core y new
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp core
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp new
      have small : ∀ c : Fin 10, prefixRoleRank (.inl c) < 10 := by decide
      exact (small a).trans_le (Nat.le_add_right _ _)

private theorem densePrefixKept_mass : (∑ i, (densePrefixKept i).length) = 91 := by
  have exactLength (i : Fin 5) : (densePrefixKept i).length = densePrefixWidth i := by
    rw [densePrefixKept,List.length_take,densePrefixTemplate_length,min_eq_left]
    exact show densePrefixWidth i ≤ 22 by unfold densePrefixWidth; split <;> decide
  simp only [exactLength]
  decide

private theorem densePrefixTemplate_pruning : removeOppositeIntersections densePrefixTemplate = densePrefixTemplate := by
  funext i
  refine (removeOppositeIntersections_sublist _ _).eq_of_length_le ((densePrefixTemplate_simple i).length_le_of_subset ?_)
  intro v present
  refine (removeOppositeIntersections_mem _ _ _).mpr ⟨present,?_⟩
  rintro ⟨j,earlier,u,outgoing,incoming⟩
  have prior := removeOppositeIntersections_sublist densePrefixTemplate j
  exact listBefore_ne outgoing (densePrefixTemplate_unique (ne_of_gt earlier) outgoing.1
    (prior.subset incoming.2.1) outgoing.2.1 (prior.subset incoming.1))

private theorem densePrefixObstruction_hits {n p : ℕ} {paths : Fin p → List (Fin n)}
    (rowMap : Fin 5 ↪ Fin p) (embed : PrefixRole ↪ Fin n)
    (move : ∀ {i x y}, Before densePrefixTemplate i x y → Before paths (rowMap i) (embed x) (embed y))
    (selected : Finset (Fin p)) (cover : HalfSixIntervalTriangleRowCover paths selected) :
    ∃ j : Fin 5, rowMap j ∈ selected := by
  have step {i : Fin 5} {x y : Fin 10} (h : Before prefixIntervalExample i x y) :
      Before densePrefixTemplate i (.inl x) (.inl y) := densePrefixTemplate_before.mpr h
  let bridge := threeListBridge (by decide : (2:Fin 5)≠1) (by decide : (0:Fin 5)≠2) (by decide : (0:Fin 5)≠1)
    (step (x := 0) (y := 2) (by unfold BeforeIn; decide))
    (step (x := 2) (y := 4) (by unfold BeforeIn; decide))
    (step (x := 0) (y := 4) (by unfold BeforeIn; decide))
  let cycle : DirectedRowTriangle densePrefixTemplate := DirectedRowTriangle.ofSteps
    (a := 2) (b := 3) (c := 4) (x := .inl 1) (y := .inl 3) (z := .inl 5)
    (by decide) (by decide) (by decide) (step (by unfold BeforeIn; decide))
    (step (by unfold BeforeIn; decide)) (step (by unfold BeforeIn; decide))
  let relabeled : Bridge (fun i x y => Before paths i (embed x) (embed y)) 1 :=
    bridge.mapPaths rowMap rowMap.injective (fun _ _ _ h => move h)
  let localBridge : Bridge (Before paths) 1 :=
    relabeled.mapVertices embed embed.injective (fun _ _ _ h => h)
  let localCycle := cycle.project rowMap rowMap.injective embed (fun {_ _ _} => move)
  have hit : localBridge.UsesReturnInterval (localCycle.row 0) (localCycle.vertex 0) (localCycle.vertex (0+1)) :=
    Or.inl ⟨0,rfl,move (step (i := 2) (x := 1) (y := 0) (by unfold BeforeIn; decide)),
      move (step (i := 2) (x := 2) (y := 3) (by unfold BeforeIn; decide))⟩
  obtain ⟨i,on,used⟩ := cover.2 localBridge localCycle 0 hit
  rcases used with (river | ⟨j,arc⟩) | ⟨j,row⟩
  · exact ⟨bridge.river,show localBridge.river ∈ selected from river.symm ▸ on⟩
  · exact ⟨bridge.arc j,show localBridge.arc j ∈ selected from arc.symm ▸ on⟩
  · exact ⟨cycle.row j,show localCycle.row j ∈ selected from row.symm ▸ on⟩

/-- A dense half-six family for which the nonempty-row charge pays for
the width-three repair and fails for every whole-tail row cover. -/
def DenseHalfSixPrefixSeparation (N : ℕ) (paths : Fin (N*5) → List (Fin N)) : Prop :=
  Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 6 ∧
  removeOppositeIntersections paths = paths ∧ (∑ i, (paths i).length) = 110*N ∧
  8*max N (N*5) < (∑ i, (paths i).length) ∧
  (∀ selected, HalfSixIntervalTriangleRowCover paths selected →
    6*(∑ i ∈ selected, ((paths i).length-1)) >
      (∑ i, (paths i).length) + 3*(nonemptyTriangleRepairRows paths).card) ∧
  ∃ width : Fin (N*5) → ℕ,
    IsEmpty (DirectedRowTriangle (fun i => (paths i).take (width i))) ∧
    HalfSixIntervalTrianglesSafe (fun i => (paths i).take (width i)) ∧
    (∑ i, ((paths i).length-width i)) = 19*N ∧
    6*(∑ i, ((paths i).length-width i)) ≤ (∑ i, (paths i).length) + 3*(nonemptyTriangleRepairRows paths).card

private theorem densePrefixSeparation_of_supports {N : ℕ} (positive : 0<N)
    (supports : Fin N → List (Fin N)) (embed : Fin N → PrefixRole ↪ Fin N)
    (role : Fin N → PrefixRole) (roleEmbed : ∀ g a, role (embed g a) = a)
    (covered : ∀ g a, embed g a ∈ supports g)
    (girth : (12:ℕ∞) < (pathIncidenceGraph supports).egirth) :
    DenseHalfSixPrefixSeparation N (supportTemplateRows densePrefixTemplate embed) := by
  classical
  let paths := supportTemplateRows densePrefixTemplate embed
  change DenseHalfSixPrefixSeparation N paths
  unfold DenseHalfSixPrefixSeparation
  let index : Fin N × Fin 5 ≃ Fin (N*5) := finProdFinEquiv
  have mapped (g : Fin N) (i : Fin 5) : paths (index (g,i)) = (densePrefixTemplate i).map (embed g) := by
    simp [paths,supportTemplateRows,index]
  have length (i : Fin (N*5)) : (paths i).length = 22 := by
    obtain ⟨⟨g,s⟩,rfl⟩ := index.surjective i
    rw [mapped,List.length_map,densePrefixTemplate_length]
  have simple (i : Fin (N*5)) : (paths i).Nodup := by
    obtain ⟨⟨g,s⟩,rfl⟩ := index.surjective i
    rw [mapped]
    exact (densePrefixTemplate_simple _).map (embed g).injective
  have present : ∀ i, paths i≠[] := fun i => List.length_pos_iff.mp (by rw [length]; decide)
  have mass : (∑ i, (paths i).length)=110*N := by simp [length]; ring
  have count : (nonemptyTriangleRepairRows paths).card=N*5 := by simp [nonemptyTriangleRepairRows,present]
  have short : (4:ℕ∞)<(pathIncidenceGraph supports).egirth := (by decide : (4:ℕ∞)≤12).trans_lt girth
  have pruning : removeOppositeIntersections paths=paths := by
    change removeOppositeIntersections (supportTemplateRows densePrefixTemplate embed) = _
    rw [removeOppositeIntersections_supportTemplateRows _ _ supports densePrefixTemplate_simple covered short,
      densePrefixTemplate_pruning]
  refine ⟨?_,fun i => ⟨present i,simple i⟩,?_,pruning,mass,?_,?_,?_⟩
  · intro i j equal
    obtain ⟨⟨g,a⟩,rfl⟩ := index.surjective i
    obtain ⟨⟨h,b⟩,rfl⟩ := index.surjective j
    rw [mapped,mapped] at equal
    have sameOwner : g=h := by
      by_contra apart
      obtain ⟨x,y,onX,onY,different⟩ : ∃ x y, x ∈ densePrefixTemplate a ∧ y ∈ densePrefixTemplate a ∧ x≠y := by
        let left := (densePrefixTemplate a)[0]'(by rw [densePrefixTemplate_length]; decide)
        let right := (densePrefixTemplate a)[1]'(by rw [densePrefixTemplate_length]; decide)
        exact ⟨left,right,List.getElem_mem _,List.getElem_mem _,fun eq =>
          (by decide : (0:ℕ)≠1) ((densePrefixTemplate_simple a).getElem_inj_iff.mp eq)⟩
      have onBoth {z} (onRow : z ∈ densePrefixTemplate a) : embed g z ∈ supports h := by
        obtain ⟨w,_,same⟩ := List.mem_map.mp (equal ▸ List.mem_map_of_mem (f := embed g) onRow)
        exact same ▸ covered h w
      exact different ((embed g).injective (pathIncidenceGraph_unique_intersections_of_egirth short apart
        (covered g x) (onBoth onX) (covered g y) (onBoth onY)))
    subst h
    have sameRows : densePrefixTemplate a=densePrefixTemplate b := List.map_injective_iff.mpr (embed g).injective equal
    have noDuplicates : ∀ a b : Fin 5, densePrefixTemplate a = densePrefixTemplate b → a=b := by decide
    rw [noDuplicates _ _ sameRows]
  · exact supportTemplateRows_halfFree _ _ supports densePrefixTemplate_simple (densePrefixTemplate_halfFree 6) covered girth
  · rw [mass,max_eq_right (by omega : N≤N*5)]
    omega
  · intro selected covers
    have move {g : Fin N} {i : Fin 5} {x y : PrefixRole} (step : Before densePrefixTemplate i x y) :
        Before paths (index (g,i)) (embed g x) (embed g y) := by
      simpa only [BeforeIn,mapped] using
        listBefore_map (embed g) ((densePrefixTemplate_simple i).map (embed g).injective) step
    have everyOwner (g : Fin N) : ∃ j : Fin 5, index (g,j) ∈ selected :=
      densePrefixObstruction_hits
        ⟨fun j => index (g,j),fun _ _ equal => congrArg Prod.snd (index.injective equal)⟩
        (embed g) (fun {_ _ _} => move) selected covers
    choose chosen on using everyOwner
    let mark (g : Fin N) := index (g,chosen g)
    have markInj : Function.Injective mark := fun _ _ equal => congrArg Prod.fst (index.injective equal)
    have subset : univ.image mark ⊆ selected := by
      intro i contained
      obtain ⟨g,_,rfl⟩ := mem_image.mp contained
      exact on g
    have atLeast := card_le_card subset
    rw [card_image_of_injective _ markInj] at atLeast
    simp at atLeast
    rw [mass,count]
    simp [length]
    omega
  · let width (i : Fin (N*5)) := densePrefixWidth (index.symm i).2
    let kept := supportTemplateRows densePrefixKept embed
    have takeEq (i : Fin (N*5)) : kept i = (paths i).take (width i) := by
      simp [kept,paths,supportTemplateRows,densePrefixKept,width,index,List.map_take]
    have keptMass : (∑ i, (kept i).length) = N*91 := by
      unfold kept
      rw [supportTemplateRows_total_length,densePrefixKept_mass]
    have fit (i : Fin (N*5)) : width i ≤ (paths i).length := by
      rw [length]
      unfold width densePrefixWidth
      split <;> decide
    have debit : (∑ i, ((paths i).length-width i)) + (∑ i, (kept i).length) = ∑ i, (paths i).length := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [takeEq,List.length_take,min_eq_left (fit i),Nat.sub_add_cancel (fit i)]
    have cost : (∑ i, ((paths i).length-width i))=19*N := by omega
    have triangleFree : IsEmpty (DirectedRowTriangle (fun i => (paths i).take (width i))) := by
      rw [← funext takeEq]
      have compare {i x y} (h : Before kept i x y) : prefixRoleRank (role x) < prefixRoleRank (role y) := by
        have ordered : (kept i).Pairwise (fun a b => prefixRoleRank (role a) < prefixRoleRank (role b)) := by
          unfold kept supportTemplateRows
          rw [List.pairwise_map]
          exact (densePrefixKept_ordered _).imp (fun forward => by simpa only [roleEmbed] using forward)
        have first := List.idxOf_lt_length_of_mem h.1
        have last := List.idxOf_lt_length_of_mem h.2.1
        have rank := List.pairwise_iff_getElem.mp ordered _ _ first last h.2.2
        rwa [List.getElem_idxOf first,List.getElem_idxOf last] at rank
      refine ⟨fun cycle => ?_⟩
      have one := compare (cycle.step 0)
      have two := compare (cycle.step 1)
      have three := compare (cycle.step 2)
      change prefixRoleRank (role (cycle.vertex 0)) < prefixRoleRank (role (cycle.vertex 1)) at one
      change prefixRoleRank (role (cycle.vertex 1)) < prefixRoleRank (role (cycle.vertex 2)) at two
      change prefixRoleRank (role (cycle.vertex 2)) < prefixRoleRank (role (cycle.vertex 0)) at three
      omega
    refine ⟨width,triangleFree,?_,cost,?_⟩
    · exact ⟨fun _ pattern => (triangleFree.false (DirectedRowTriangle.ofTerminalPattern pattern)).elim,
        fun _ cycle _ _ => triangleFree.false cycle⟩
    · rw [cost,count,mass]
      omega
/-- Realize finitely many roles on equally many owner and vertex labels, with incidence girth above twelve. -/
theorem exists_ranked_role_supports (U : Type) [Fintype U] [Nonempty U] :
    ∃ N : ℕ, 0<N ∧ ∃ (supports : Fin N → List (Fin N)) (embed : Fin N → U ↪ Fin N) (role : Fin N → U),
      (∀ g a, role (embed g a)=a) ∧ (∀ g a, embed g a ∈ supports g) ∧
      (12:ℕ∞)<(pathIncidenceGraph supports).egirth := by
  classical
  let D := Fintype.card U
  let G := ReducedWordGroup (D*D) 12
  let _ : Fintype (ReducedWordBall (D*D) 12) := Fintype.ofFinite _
  let _ : Fintype G := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (D*D) 12)))
  let N := D*Fintype.card G
  have positive : 0<N := Nat.mul_pos Fintype.card_pos (Fintype.card_pos_iff.mpr ⟨1⟩)
  let labels : Fin D × G ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let roleName : U ≃ Fin D := Fintype.equivFin U
  let raw : Fin D × G → List (Fin D × G) := reducedWordBipartiteSupport
  let supports (g : Fin N) := (raw (labels.symm g)).map labels
  have mappedMem (g x : Fin N) : labels.symm x∈raw (labels.symm g) ↔ x∈supports g := by
    constructor
    · intro present
      exact List.mem_map.mpr ⟨_,present,labels.apply_symm_apply _⟩
    · rintro present
      obtain ⟨v,on,eq⟩ := List.mem_map.mp present
      exact (show v=labels.symm x by simpa only [Equiv.symm_apply_apply] using congrArg labels.symm eq) ▸ on
  have sameGraph : (pathIncidenceGraph supports) ≃g (pathIncidenceGraph raw) :=
    { toEquiv := Equiv.sumCongr labels.symm labels.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b
        · rfl
        · exact mappedMem _ _
        · exact mappedMem _ _
        · rfl }
  have girth : (12:ℕ∞)<(pathIncidenceGraph supports).egirth := by
    rw [sameGraph.egirth_eq]
    exact reducedWordBipartiteSupport_egirth D D 12
  let point (g : Fin N) (a : U) : Fin D × G :=
    (roleName a,reducedWordPermutation (finProdFinEquiv ((labels.symm g).1,roleName a))*(labels.symm g).2)
  let embed (g : Fin N) : U ↪ Fin N :=
    ⟨fun a => labels (point g a),fun _ _ eq => roleName.injective (congrArg Prod.fst (labels.injective eq))⟩
  let role (x : Fin N) : U := roleName.symm (labels.symm x).1
  have roleEmbed (g : Fin N) (a : U) : role (embed g a)=a := by
    change roleName.symm (labels.symm (labels (point g a))).1 = a
    simp [point]
  have covered (g : Fin N) (a : U) : embed g a∈supports g :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨roleName a,rfl⟩,rfl⟩
  exact ⟨N,positive,supports,embed,role,roleEmbed,covered,girth⟩

/-- The width-three savings survive in the dense regime. Each high-girth support
uses the same vertex roles, so the retained rank order agrees across supports. -/
theorem exists_dense_half_six_prefix_width_charge_gap :
    ∃ N : ℕ, 0<N ∧ ∃ paths : Fin (N*5) → List (Fin N), DenseHalfSixPrefixSeparation N paths := by
  obtain ⟨N,positive,supports,embed,role,roleEmbed,covered,girth⟩ := exists_ranked_role_supports PrefixRole
  exact ⟨N,positive,_,densePrefixSeparation_of_supports positive supports embed role roleEmbed covered girth⟩

private abbrev MixedPrefixRole := PrefixRole ⊕ Fin 375

private abbrev mixedPrefixIndex : Fin 5 ⊕ Fin 2 ≃ Fin 7 := finSumFinEquiv

private def mixedPrefixRows (left : Fin 5 → List PrefixRole) (right : Fin 2 → List (Fin 375))
    (i : Fin 7) : List MixedPrefixRole := sumListRows left right (mixedPrefixIndex.symm i)

private abbrev mixedPrefixTemplate := mixedPrefixRows densePrefixTemplate (oppositeRows 375)

private def retainedMirrorRows (i : Fin 2) : List (Fin 375) := if i=0 then List.finRange 375 else [0]

private theorem mixedPrefixRows_left (left : Fin 5 → List PrefixRole) (right : Fin 2 → List (Fin 375))
    (i : Fin 5) : mixedPrefixRows left right (mixedPrefixIndex (.inl i)) = (left i).map Sum.inl := by
  simp [mixedPrefixRows,sumListRows]

private theorem mixedPrefixRows_right (left : Fin 5 → List PrefixRole) (right : Fin 2 → List (Fin 375))
    (i : Fin 2) : mixedPrefixRows left right (mixedPrefixIndex (.inr i)) = (right i).map Sum.inr := by
  simp [mixedPrefixRows,sumListRows]

private theorem mixedPrefixTemplate_left (i : Fin 5) :
    mixedPrefixTemplate (mixedPrefixIndex (.inl i)) = (densePrefixTemplate i).map Sum.inl :=
  mixedPrefixRows_left _ _ _

private theorem mixedPrefixTemplate_right (i : Fin 2) :
    mixedPrefixTemplate (mixedPrefixIndex (.inr i)) = (oppositeRows 375 i).map Sum.inr :=
  mixedPrefixRows_right _ _ _

private theorem mixedPrefixTemplate_simple (i : Fin 7) : (mixedPrefixTemplate i).Nodup := by
  obtain ⟨i | i,rfl⟩ := mixedPrefixIndex.surjective i
  · rw [mixedPrefixTemplate_left]
    exact (densePrefixTemplate_simple i).map Sum.inl_injective
  · rw [mixedPrefixTemplate_right]
    exact (oppositeRows_simple 375 i).map Sum.inr_injective

private theorem mixedPrefixTemplate_halfFree (cutoff : ℕ) : HalfBridgeFree (Before mixedPrefixTemplate) cutoff := by
  intro d short bridge earlier
  let decoded := bridge.mapPaths mixedPrefixIndex.symm mixedPrefixIndex.symm.injective (fun _ _ _ h => h)
    (after := Before (sumListRows densePrefixTemplate (oppositeRows 375)))
  cases h : decoded.river with
  | inl i =>
    obtain ⟨localBridge,river,arcs,_⟩ := sumListRows_project_bridge_left densePrefixTemplate_simple decoded h
    apply densePrefixTemplate_halfFree cutoff short localBridge
    have root := congrArg mixedPrefixIndex river
    have last := congrArg mixedPrefixIndex (arcs (Fin.last d))
    change mixedPrefixIndex (.inl localBridge.river) = mixedPrefixIndex (mixedPrefixIndex.symm bridge.river) at root
    change mixedPrefixIndex (.inl (localBridge.arc (Fin.last d))) =
      mixedPrefixIndex (mixedPrefixIndex.symm (bridge.arc (Fin.last d))) at last
    simp only [Equiv.apply_symm_apply] at root last
    rw [← root,← last] at earlier
    exact earlier
  | inr i =>
    obtain ⟨localBridge,_,_,_⟩ := sumListRows_project_bridge_right densePrefixTemplate_simple
      (oppositeRows_simple 375) decoded h
    exact (oppositeRows_bridge_free 375 cutoff short).false localBridge

private theorem mixedPrefixTemplate_left_member {i : Fin 7} {x : PrefixRole}
    (on : Sum.inl x ∈ mixedPrefixTemplate i) : ∃ j : Fin 5, i=mixedPrefixIndex (.inl j) ∧ x∈densePrefixTemplate j := by
  obtain ⟨j | j,rfl⟩ := mixedPrefixIndex.surjective i
  · exact ⟨j,rfl,by simpa [mixedPrefixTemplate_left] using on⟩
  · simp [mixedPrefixTemplate_right] at on

private theorem mixedPrefixTemplate_right_before {i : Fin 2} {x y : Fin 375} :
    Before mixedPrefixTemplate (mixedPrefixIndex (.inr i)) (.inr x) (.inr y) ↔ Before (oppositeRows 375) i x y := by
  have other : Before (fun j => (oppositeRows 375 j).map (Sum.inr : Fin 375 → MixedPrefixRole))
      i (.inr x) (.inr y) ↔ Before (oppositeRows 375) i x y :=
    mappedTemplate_before_iff (⟨Sum.inr,Sum.inr_injective⟩ : Fin 375 ↪ MixedPrefixRole)
      (oppositeRows_simple 375 i)
  simpa only [BeforeIn,mixedPrefixTemplate_right] using other

private theorem mixedPrefixTemplate_pruning :
    removeOppositeIntersections mixedPrefixTemplate = mixedPrefixRows densePrefixTemplate retainedMirrorRows := by
  let pruned := removeOppositeIntersections mixedPrefixTemplate
  have leftKept (i : Fin 5) : pruned (mixedPrefixIndex (.inl i)) = mixedPrefixTemplate (mixedPrefixIndex (.inl i)) := by
    let row := mixedPrefixIndex (.inl i)
    have simple := mixedPrefixTemplate_simple row
    refine (removeOppositeIntersections_sublist _ _).eq_of_length_le (simple.length_le_of_subset ?_)
    intro w present
    refine (removeOppositeIntersections_mem _ _ _).mpr ⟨present,?_⟩
    rintro ⟨j,earlier,u,forward,reverse⟩
    have orig := (removeOppositeIntersections_sublist mixedPrefixTemplate j).subset
    have core (z : MixedPrefixRole) (on : z ∈ mixedPrefixTemplate row) : ∃ x : PrefixRole, z=Sum.inl x := by
      rw [show row=mixedPrefixIndex (.inl i) from rfl,mixedPrefixTemplate_left] at on
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
      exact ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := core w forward.1
    obtain ⟨y,rfl⟩ := core u forward.2.1
    obtain ⟨a,rowEq,ax⟩ := mixedPrefixTemplate_left_member (orig reverse.2.1)
    have ay : y∈densePrefixTemplate a := by simpa [rowEq,mixedPrefixTemplate_left] using orig reverse.1
    have ix : x∈densePrefixTemplate i := by simpa [row,mixedPrefixTemplate_left] using forward.1
    have iy : y∈densePrefixTemplate i := by simpa [row,mixedPrefixTemplate_left] using forward.2.1
    have different : i≠a := fun eq => (ne_of_lt earlier) (rowEq.trans (by simp [eq]))
    exact listBefore_ne forward (congrArg Sum.inl (densePrefixTemplate_unique different ix ax iy ay))
  have firstKept : pruned (mixedPrefixIndex (.inr 0)) = mixedPrefixTemplate (mixedPrefixIndex (.inr 0)) := by
    let row := mixedPrefixIndex (.inr 0)
    have simple := mixedPrefixTemplate_simple row
    refine (removeOppositeIntersections_sublist _ _).eq_of_length_le (simple.length_le_of_subset ?_)
    intro w present
    refine (removeOppositeIntersections_mem _ _ _).mpr ⟨present,?_⟩
    rintro ⟨j,earlier,u,forward,reverse⟩
    obtain ⟨k | k,rfl⟩ := mixedPrefixIndex.surjective j
    · rw [show row=mixedPrefixIndex (.inr 0) from rfl,mixedPrefixTemplate_right] at present
      obtain ⟨x,_,eq⟩ := List.mem_map.mp present
      have old := (removeOppositeIntersections_sublist mixedPrefixTemplate _).subset reverse.2.1
      rw [← eq,mixedPrefixTemplate_left] at old
      simp at old
    · change 5+k.val < 5 at earlier
      omega
  have secondKept : pruned (mixedPrefixIndex (.inr 1)) = [Sum.inr 0] := by
    let row := mixedPrefixIndex (.inr 1)
    have simple := (removeOppositeIntersections_sublist mixedPrefixTemplate row).nodup (mixedPrefixTemplate_simple row)
    let lastVertex : MixedPrefixRole := Sum.inr 0
    have memberIff (w : MixedPrefixRole) : w ∈ pruned row ↔ w = lastVertex := by
      rw [removeOppositeIntersections_mem]
      constructor
      · rintro ⟨on,notLost⟩
        rw [show row=mixedPrefixIndex (.inr 1) from rfl,mixedPrefixTemplate_right] at on
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
        by_contra different
        have positive : 0<x.val := Nat.pos_of_ne_zero fun eq => different (congrArg Sum.inr (Fin.ext eq))
        have reverse := mixedPrefixTemplate_right_before.mpr ((oppositeRows_descending (x := x) (y := 0)).mpr positive)
        have forward := mixedPrefixTemplate_right_before.mpr ((oppositeRows_ascending (x := 0) (y := x)).mpr positive)
        have prior : Before pruned (mixedPrefixIndex (.inr 0)) lastVertex (.inr x) := by
          simpa only [BeforeIn,firstKept,lastVertex] using forward
        exact notLost ⟨mixedPrefixIndex (.inr 0),by decide,lastVertex,reverse,prior⟩
      · rintro rfl
        refine ⟨?_,?_⟩
        · rw [show row=mixedPrefixIndex (.inr 1) from rfl,mixedPrefixTemplate_right]
          exact List.mem_map_of_mem (by decide : (0:Fin 375) ∈ oppositeRows 375 1)
        · rintro ⟨j,_,u,forward,_⟩
          have on := forward.2.1
          rw [show row=mixedPrefixIndex (.inr 1) from rfl,mixedPrefixTemplate_right] at on
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
          exact not_lt_zero (oppositeRows_descending.mp (mixedPrefixTemplate_right_before.mp forward))
    have singleton : (pruned row).toFinset={lastVertex} := by ext w; simp [memberIff]
    have one : (pruned row).length=1 := by rw [← List.toFinset_card_of_nodup simple,singleton,card_singleton]
    obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp one
    exact eq.trans (congrArg (fun x => [x]) ((memberIff w).mp (eq.symm ▸ List.mem_singleton_self w)))
  funext i
  change pruned i = mixedPrefixRows densePrefixTemplate retainedMirrorRows i
  obtain ⟨i | i,rfl⟩ := mixedPrefixIndex.surjective i
  · rw [leftKept,mixedPrefixTemplate_left,mixedPrefixRows_left]
  · fin_cases i
    · change pruned (mixedPrefixIndex (.inr (0 : Fin 2))) = _
      rw [firstKept,mixedPrefixTemplate_right,mixedPrefixRows_right]
      rfl
    · change pruned (mixedPrefixIndex (.inr (1 : Fin 2))) = _
      rw [secondKept,mixedPrefixRows_right]
      rfl

private theorem mixedPrefixRows_mass (left : Fin 5 → List PrefixRole) (right : Fin 2 → List (Fin 375)) :
    (∑ i, (mixedPrefixRows left right i).length)=(∑ i, (left i).length)+(∑ i, (right i).length) := by
  unfold mixedPrefixRows
  rw [Equiv.sum_comp mixedPrefixIndex.symm (fun i => (sumListRows left right i).length),Fintype.sum_sum_type]
  simp [sumListRows]

private abbrev mixedPrefixPruned := mixedPrefixRows densePrefixTemplate retainedMirrorRows

private abbrev mixedPrefixKept := mixedPrefixRows densePrefixKept retainedMirrorRows

private theorem mixedPrefixPruned_positive (i : Fin 7) : 0 < (mixedPrefixPruned i).length := by
  obtain ⟨j | j,rfl⟩ := mixedPrefixIndex.surjective i
  · rw [show mixedPrefixPruned _ = (densePrefixTemplate j).map Sum.inl from mixedPrefixRows_left _ _ _,
      List.length_map,densePrefixTemplate_length]
    decide
  · rw [show mixedPrefixPruned _ = (retainedMirrorRows j).map Sum.inr from mixedPrefixRows_right _ _ _,
      List.length_map]
    unfold retainedMirrorRows
    split <;> simp only [List.length_finRange,List.length_singleton] <;> decide

private def mixedPrefixWidth (i : Fin 7) : ℕ :=
  Sum.elim densePrefixWidth (fun j => (retainedMirrorRows j).length) (mixedPrefixIndex.symm i)

private theorem mixedPrefixKept_take (i : Fin 7) :
    mixedPrefixKept i = (mixedPrefixPruned i).take (mixedPrefixWidth i) := by
  obtain ⟨j | j,rfl⟩ := mixedPrefixIndex.surjective i
  · change mixedPrefixRows densePrefixKept retainedMirrorRows _ =
      (mixedPrefixRows densePrefixTemplate retainedMirrorRows _).take _
    rw [mixedPrefixRows_left,mixedPrefixRows_left]
    simp [mixedPrefixWidth,densePrefixKept,List.map_take]
  · change mixedPrefixRows densePrefixKept retainedMirrorRows _ =
      (mixedPrefixRows densePrefixTemplate retainedMirrorRows _).take _
    rw [mixedPrefixRows_right,mixedPrefixRows_right]
    simp [mixedPrefixWidth,List.take_of_length_le]

private def mixedPrefixRank : MixedPrefixRole → ℕ := Sum.elim prefixRoleRank (·.val)

private theorem mixedPrefixKept_ordered (i : Fin 7) :
    (mixedPrefixKept i).Pairwise (fun x y => mixedPrefixRank x < mixedPrefixRank y) := by
  obtain ⟨j | j,rfl⟩ := mixedPrefixIndex.surjective i
  · rw [show mixedPrefixKept _ = (densePrefixKept j).map Sum.inl from mixedPrefixRows_left _ _ _,List.pairwise_map]
    exact densePrefixKept_ordered j
  · rw [show mixedPrefixKept _ = (retainedMirrorRows j).map Sum.inr from mixedPrefixRows_right _ _ _,List.pairwise_map]
    unfold retainedMirrorRows
    split
    · exact List.pairwise_lt_finRange _
    · exact List.pairwise_singleton _ _

private theorem mixedPrefixTemplate_mass : (∑ i, (mixedPrefixTemplate i).length)=860 := by
  change (∑ i, (mixedPrefixRows densePrefixTemplate (oppositeRows 375) i).length)=860
  rw [mixedPrefixRows_mass]
  have lengths (i : Fin 2) : (oppositeRows 375 i).length=375 := by
    unfold oppositeRows
    split <;> simp only [List.length_finRange,List.length_ofFn]
  simp [densePrefixTemplate_length,lengths]

private theorem mixedPrefixPruned_mass : (∑ i, (mixedPrefixPruned i).length)=486 := by
  change (∑ i, (mixedPrefixRows densePrefixTemplate retainedMirrorRows i).length)=486
  rw [mixedPrefixRows_mass]
  simp [densePrefixTemplate_length,Fin.sum_univ_two,retainedMirrorRows]

private theorem mixedPrefixKept_mass : (∑ i, (mixedPrefixKept i).length)=467 := by
  change (∑ i, (mixedPrefixRows densePrefixKept retainedMirrorRows i).length)=467
  rw [mixedPrefixRows_mass,densePrefixKept_mass]
  simp [Fin.sum_univ_two,retainedMirrorRows]

/-- Exact mass comparison for two ways to repair the same pruned family
before original-average cleaning. -/
def DenseHalfSixOriginalPrefixGap (N : ℕ) (paths : Fin (N*7) → List (Fin N)) : Prop :=
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  (∀ i, (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 6 ∧ M=860*N ∧
  (∑ i, (pruned i).length)=486*N ∧
  (∀ selected, HalfSixIntervalTriangleRowCover pruned selected →
    let tail i := if i ∈ selected then (pruned i).take 1 else pruned i
    24*(∑ i, (tail i).length)<13*M ∧ N*7<2*(nonemptyTriangleRepairRows tail).card) ∧
  (∃ width : Fin (N*7) → ℕ,
    let kept i := (pruned i).take (width i)
    HalfSixIntervalTrianglesSafe kept ∧ (∑ i, (kept i).length)=467*N ∧ 13*M≤24*(∑ i, (kept i).length)) ∧
  ∃ v≤N, ∃ q≤N*7, ∃ clean : Fin q → List (Fin v),
    Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
    M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps N (N*7) M clean

/-- At the original averages, the safe prefix repair passes the exact mass test,
while every whole-tail interval row cover fails both support tests. -/
theorem exists_dense_half_six_original_average_prefix_gap :
    ∃ N : ℕ, 0<N ∧ ∃ paths : Fin (N*7) → List (Fin N), DenseHalfSixOriginalPrefixGap N paths := by
  classical
  obtain ⟨N,positive,supports,embed,role,roleEmbed,covered,girth⟩ := exists_ranked_role_supports MixedPrefixRole
  let paths := supportTemplateRows mixedPrefixTemplate embed
  let pruned := removeOppositeIntersections paths
  let kept := supportTemplateRows mixedPrefixKept embed
  let index : Fin N × Fin 7 ≃ Fin (N*7) := finProdFinEquiv
  let width (i : Fin (N*7)) := mixedPrefixWidth (index.symm i).2
  have small : (4:ℕ∞)<(pathIncidenceGraph supports).egirth := (by decide : (4:ℕ∞)≤12).trans_lt girth
  have prunedEq : pruned=supportTemplateRows mixedPrefixPruned embed := by
    change removeOppositeIntersections (supportTemplateRows mixedPrefixTemplate embed) = _
    rw [removeOppositeIntersections_supportTemplateRows _ _ supports mixedPrefixTemplate_simple covered small,
      mixedPrefixTemplate_pruning]
  have takeEq (i : Fin (N*7)) : kept i=(pruned i).take (width i) := by
    simp [kept,prunedEq,supportTemplateRows,mixedPrefixKept_take,width,index,List.map_take]
  have prunedPositive (i : Fin (N*7)) : 0 < (pruned i).length := by
    rw [prunedEq]
    simpa only [supportTemplateRows,List.length_map] using mixedPrefixPruned_positive (index.symm i).2
  have mass : (∑ i,(paths i).length) = 860*N := by
    unfold paths
    rw [supportTemplateRows_total_length,mixedPrefixTemplate_mass,Nat.mul_comm]
  have prunedMass : (∑ i,(pruned i).length) = 486*N := by
    rw [prunedEq,supportTemplateRows_total_length,mixedPrefixPruned_mass,Nat.mul_comm]
  have keptMass : (∑ i,(kept i).length) = 467*N := by
    unfold kept
    rw [supportTemplateRows_total_length,mixedPrefixKept_mass,Nat.mul_comm]
  have free : HalfBridgeFree (Before paths) 6 :=
    supportTemplateRows_halfFree _ _ supports mixedPrefixTemplate_simple (mixedPrefixTemplate_halfFree 6) covered girth
  have simple (i : Fin (N*7)) : (paths i).Nodup :=
    (mixedPrefixTemplate_simple _).map (embed _).injective
  have toPruned (i : Fin (N*7)) : (kept i).Sublist (pruned i) := by
    rw [takeEq]
    exact List.take_sublist _ _
  have unique {a b x y} (apart : a≠b) (ax : x∈kept a) (bx : x∈kept b) (ay : y∈kept a) (by' : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) apart
      ((toPruned a).subset ax) ((toPruned b).subset bx) ((toPruned a).subset ay) ((toPruned b).subset by')
  have safe : HalfSixIntervalTrianglesSafe kept := by
    have ltRank {i x y} (step : Before kept i x y) : mixedPrefixRank (role x)<mixedPrefixRank (role y) := by
      have rowOrdered : (kept i).Pairwise (fun x y => mixedPrefixRank (role x)<mixedPrefixRank (role y)) := by
        unfold kept supportTemplateRows
        rw [List.pairwise_map]
        exact (mixedPrefixKept_ordered _).imp (fun step => by simpa only [roleEmbed] using step)
      have left := List.idxOf_lt_length_of_mem step.1
      have right := List.idxOf_lt_length_of_mem step.2.1
      have order := List.pairwise_iff_getElem.mp rowOrdered _ _ left right step.2.2
      rwa [List.getElem_idxOf left,List.getElem_idxOf right] at order
    have noCycle (c : DirectedRowTriangle kept) : False := by
      have first := ltRank (c.step 0)
      have second := ltRank (c.step 1)
      have last := ltRank (c.step 2)
      change mixedPrefixRank (role (c.vertex 0)) < mixedPrefixRank (role (c.vertex 1)) at first
      change mixedPrefixRank (role (c.vertex 1)) < mixedPrefixRank (role (c.vertex 2)) at second
      change mixedPrefixRank (role (c.vertex 2)) < mixedPrefixRank (role (c.vertex 0)) at last
      omega
    exact ⟨fun _ pattern => (noCycle (DirectedRowTriangle.ofTerminalPattern pattern)).elim,
      fun _ cycle _ _ => noCycle cycle⟩
  have pays : 13*(∑ i, (paths i).length) ≤ 24*(∑ i, (kept i).length) := by
    rw [mass,keptMass]
    omega
  refine ⟨N,positive,paths,?_⟩
  unfold DenseHalfSixOriginalPrefixGap
  refine ⟨simple,free,mass,prunedMass,?_,?_,?_⟩
  · intro selected cover
    let tail (i : Fin (N*7)) := if i ∈ selected then (pruned i).take 1 else pruned i
    change 24*(∑ i, (tail i).length)<13*(∑ i, (paths i).length) ∧ N*7<2*(nonemptyTriangleRepairRows tail).card
    let slot (j : Fin 5) := mixedPrefixIndex (.inl j)
    have relabeled (g : Fin N) (j : Fin 5) : pruned (index (g,slot j)) =
        (densePrefixTemplate j).map (fun a => embed g (Sum.inl a)) := by
      simp [prunedEq,supportTemplateRows,index,slot,mixedPrefixRows_left,mixedPrefixPruned,List.map_map,Function.comp_def]
    have everyOwner (g : Fin N) : ∃ j : Fin 5, index (g,slot j) ∈ selected := by
      let rows : Fin 5 ↪ Fin (N*7) := ⟨fun j => index (g,slot j),fun _ _ equal =>
        Sum.inl_injective (mixedPrefixIndex.injective (congrArg Prod.snd (index.injective equal)))⟩
      let names : PrefixRole ↪ Fin N := ⟨fun a => embed g (.inl a),fun _ _ e => Sum.inl_injective ((embed g).injective e)⟩
      apply densePrefixObstruction_hits rows names _ selected cover
      intro i x y step
      change Before pruned (index (g,slot i)) (embed g (.inl x)) (embed g (.inl y))
      simpa only [BeforeIn,relabeled] using
        listBefore_map (fun a : PrefixRole => embed g (.inl a))
          ((densePrefixTemplate_simple i).map names.injective) step
    choose chosen inside using everyOwner
    let mark (g : Fin N) := index (g,slot (chosen g))
    let chosenRows := univ.image mark
    have onSelected : chosenRows ⊆ selected := by
      intro i member
      obtain ⟨g,_,rfl⟩ := mem_image.mp member
      exact inside g
    have chosenCount : chosenRows.card=N := by
      simp [chosenRows,card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst (index.injective eq) : Function.Injective mark)]
    have cost : 21*N≤∑ i ∈ selected, ((pruned i).length-1) := by
      calc
        21*N = ∑ i ∈ chosenRows, 21 := by simp [chosenCount,Nat.mul_comm]
        _ = ∑ i ∈ chosenRows, ((pruned i).length-1) := by
          apply sum_congr rfl
          intro i member
          obtain ⟨g,_,rfl⟩ := mem_image.mp member
          change 21=(pruned (index (g,slot (chosen g)))).length-1
          rw [relabeled,List.length_map,densePrefixTemplate_length]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg onSelected (fun _ _ _ => Nat.zero_le _)
    have positiveTail (i : Fin (N*7)) : 0 < (tail i).length := by
      by_cases on : i ∈ selected <;> simp [tail,on,List.length_take,prunedPositive i]
    have tailCount : (nonemptyTriangleRepairRows tail).card=N*7 := by
      simp [nonemptyTriangleRepairRows,fun i => List.length_pos_iff.mp (positiveTail i)]
    have debit : (∑ i ∈ selected, ((pruned i).length-1))+(∑ i, (tail i).length) = ∑ i, (pruned i).length := by
      have filterSelected : (univ : Finset (Fin (N*7))).filter (· ∈ selected)=selected := by ext i; simp
      conv_lhs => arg 1; rw [← filterSelected,sum_filter]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases on : i ∈ selected
      · simp [tail,on,List.length_take,Nat.min_eq_left (prunedPositive i),Nat.sub_add_cancel (prunedPositive i)]
      · simp [tail,on]
    rw [mass,tailCount]
    omega
  · exact ⟨width,by rw [← funext takeEq]; exact safe,by rw [← funext takeEq]; exact keptMass,
      by rw [← funext takeEq]; exact pays⟩
  · have hp : 0<N*7 := by omega
    have dense : N≤∑ i, (paths i).length := by rw [mass]; omega
    have long : N*7≤∑ i, (paths i).length := by rw [mass]; omega
    obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,remain,upper,caps⟩ :=
      regularization_list_frozen_half_six_of_interval_repair_support paths kept simple free
        (fun i => (toPruned i).trans (removeOppositeIntersections_sublist paths i))
        (fun {_ _ _ _} => unique) safe positive hp dense long (Or.inl pays)
    have large : 4*(N*7)<∑ i, (paths i).length := by rw [mass]; omega
    obtain ⟨distinct,live⟩ := frozen_length_distinct_of_large_mean cleanSimple cleanFree (by decide) hp large caps
    exact ⟨v,vFit,q,qFit,clean,distinct,fun i => ⟨live i,cleanSimple i⟩,cleanFree,remain,upper,caps⟩

end OnlineReachabilityPreservers.SourceAudit
