import OnlineReachabilityPreservers.BiregularBridgeFreePaths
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
    have everyOwner (g : Fin N) : ∃ j : Fin 5, index (g,j) ∈ selected := by
      let rowMap (j : Fin 5) := index (g,j)
      have injective : Function.Injective rowMap := fun _ _ equal => congrArg Prod.snd (index.injective equal)
      let relabeled : Bridge (fun i x y => Before paths i (embed g x) (embed g y)) 1 :=
        bridge.mapPaths rowMap injective (fun _ _ _ h => move h)
      let localBridge : Bridge (Before paths) 1 :=
        relabeled.mapVertices (embed g) (embed g).injective (fun _ _ _ h => h)
      let localCycle := cycle.project rowMap injective (embed g) (fun {_ _ _} => move)
      have hit : localBridge.UsesReturnInterval (localCycle.row 0) (localCycle.vertex 0) (localCycle.vertex (0+1)) :=
        Or.inl ⟨0,rfl,move (step (i := 2) (x := 1) (y := 0) (by unfold BeforeIn; decide)),
          move (step (i := 2) (x := 2) (y := 3) (by unfold BeforeIn; decide))⟩
      obtain ⟨i,on,used⟩ := covers.2 localBridge localCycle 0 hit
      rcases used with (river | ⟨j,arc⟩) | ⟨j,row⟩
      · exact ⟨bridge.river,show localBridge.river ∈ selected from river.symm ▸ on⟩
      · exact ⟨bridge.arc j,show localBridge.arc j ∈ selected from arc.symm ▸ on⟩
      · exact ⟨cycle.row j,show localCycle.row j ∈ selected from row.symm ▸ on⟩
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

/-- The width-three savings survive in the dense regime. Each high-girth support
uses the same vertex roles, so the retained rank order agrees across supports. -/
theorem exists_dense_half_six_prefix_width_charge_gap :
    ∃ N : ℕ, 0<N ∧ ∃ paths : Fin (N*5) → List (Fin N), DenseHalfSixPrefixSeparation N paths := by
  classical
  let G := ReducedWordGroup (105*105) 12
  let _ : Fintype (ReducedWordBall (105*105) 12) := Fintype.ofFinite _
  let _ : Fintype G := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (105*105) 12)))
  let N := 105*Fintype.card G
  have positive : 0<N := Nat.mul_pos (by decide) (Fintype.card_pos_iff.mpr ⟨1⟩)
  let labels : Fin 105 × G ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let roleName : PrefixRole ≃ Fin 105 := Fintype.equivFinOfCardEq (by simp [PrefixRole])
  let raw : Fin 105 × G → List (Fin 105 × G) := reducedWordBipartiteSupport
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
    exact reducedWordBipartiteSupport_egirth 105 105 12
  let point (g : Fin N) (a : PrefixRole) : Fin 105 × G :=
    (roleName a,reducedWordPermutation (finProdFinEquiv ((labels.symm g).1,roleName a))*(labels.symm g).2)
  let embed (g : Fin N) : PrefixRole ↪ Fin N :=
    ⟨fun a => labels (point g a),fun _ _ eq => roleName.injective (congrArg Prod.fst (labels.injective eq))⟩
  let role (x : Fin N) : PrefixRole := roleName.symm (labels.symm x).1
  have roleEmbed (g : Fin N) (a : PrefixRole) : role (embed g a)=a := by
    change roleName.symm (labels.symm (labels (point g a))).1 = a
    simp [point]
  have covered (g : Fin N) (a : PrefixRole) : embed g a∈supports g :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨roleName a,rfl⟩,rfl⟩
  exact ⟨N,positive,_,densePrefixSeparation_of_supports positive supports embed role roleEmbed covered girth⟩

end OnlineReachabilityPreservers.SourceAudit
