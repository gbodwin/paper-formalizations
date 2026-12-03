import OnlineReachabilityPreservers.BiregularBridgeFreePaths
import OnlineReachabilityPreservers.HighGirthSupportTemplate
import OnlineReachabilityPreservers.HalfFiveReversePairWidthAudit
import OnlineReachabilityPreservers.FullDisjointUnion

/-! A dense fixed-cut obstruction with a mirrored alternative. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

private def clippedReverseTemplate (long : Bool) (slot : Fin 2) : List (Fin 120) :=
  (oppositeRows 120 slot).filter fun u => long || decide (u.val<10)

private theorem clippedReverseTemplate_length (long : Bool) (slot : Fin 2) :
    (clippedReverseTemplate long slot).length = if long then 120 else 10 := by
  cases long <;> fin_cases slot <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem longShortOwnerLength_sum :
    (∑ i : Fin 660, (if i.val < 60 then 120 else 10 : ℕ)) = 13200 := by
  decide +kernel

private abbrev mirroredWidthTemplate :=
  finSumListRows (oppositeRows 60) (oppositeRows 60)

private def mirroredSide (i : Fin 4) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mirroredWidthTemplate_data :
    (∀ i, (mirroredWidthTemplate i).length=60 ∧ (mirroredWidthTemplate i).Nodup ∧
      (mirroredWidthTemplate i).Sublist (oppositeRows 120 (mirroredSide i))) ∧
    ∀ v : Fin 120, (occurrences (fun i => (mirroredWidthTemplate i).toFinset) v).card=2 := by
  decide +kernel

private theorem mirroredWidthTemplate_full : BridgeFree (Before mirroredWidthTemplate) 5 := by
  have distinct : Function.Injective (oppositeRows 60) := by decide +kernel
  have valid : ∀ i, oppositeRows 60 i≠[] ∧ (oppositeRows 60 i).Nodup := by decide +kernel
  exact (finSumListRows_full _ _ distinct distinct valid valid
    (oppositeRows_bridge_free 60 5) (oppositeRows_bridge_free 60 5)).2.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Dense full-five-free input can defeat the fixed-width sparse return
condition while synchronized cuts of its long opposite pairs give a
full-five-free witness retaining six elevenths of the original mass. -/
theorem exists_dense_fixed_cut_obstruction_and_mirrored_repair :
    ∃ (n p : ℕ) (paths : Fin p → List (Fin n)),
      0<n ∧ 0<p ∧ 8*max n p ≤ (∑ i, (paths i).length) ∧
      (∀ i, (paths i).Nodup) ∧ BridgeFree (Before paths) 5 ∧
      ¬ FittedPathReturnBudget paths ∧
      ∃ q≤p, ∃ clean : Fin q → List (Fin n),
        (∀ j, ∃ i, (clean j).Sublist (paths i)) ∧
        (∀ j, (clean j).Nodup) ∧ BridgeFree (Before clean) 5 ∧
        11*(∑ j, (clean j).length)=6*(∑ i, (paths i).length) ∧
        frozenListCaps n p (∑ i, (paths i).length) clean := by
  classical
  let G := ReducedWordGroup (660*120) 12
  let _ : Fintype (ReducedWordBall (660*120) 12) := Fintype.ofFinite _
  let _ : Fintype G := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (660*120) 12)))
  let Q := Fintype.card G
  let N := 60*Q
  have qPos : 0<Q := Fintype.card_pos_iff.mpr ⟨1⟩
  have pos : 0<N := Nat.mul_pos (by decide) qPos
  let ownerNames : Fin 660 × G ≃ Fin (11*N) := Fintype.equivFinOfCardEq (by simp [N,Q]; ring)
  let vertexNames : Fin 120 × G ≃ Fin (2*N) := Fintype.equivFinOfCardEq (by simp [N,Q]; ring)
  let longNames : Fin 60 × G ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N,Q])
  let raw : Fin 660 × G → List (Fin 120 × G) := reducedWordBipartiteSupport
  let supports (g : Fin (11*N)) := (raw (ownerNames.symm g)).map vertexNames
  let embed (g : Fin (11*N)) : Fin 120 ↪ Fin (2*N) :=
    ⟨fun u => vertexNames (u,reducedWordPermutation (finProdFinEquiv ((ownerNames.symm g).1,u))*
      (ownerNames.symm g).2),fun u v same => congrArg Prod.fst (vertexNames.injective same)⟩
  have on (g) (u) : embed g u∈supports g := List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨u,rfl⟩,rfl⟩
  have girth : (10:ℕ∞)<(pathIncidenceGraph supports).egirth := by
    refine (show (10:ℕ∞)<12 by norm_num).trans_le
      ((reducedWordBipartiteSupport_egirth 660 120 12).le.trans
        (pathIncidenceGraph_egirth_le_of_embedding ownerNames.symm vertexNames.symm
          ownerNames.symm.injective vertexNames.symm.injective ?_))
    intro g x onSupport
    obtain ⟨v,member,rfl⟩ := List.mem_map.mp onSupport
    simpa only [Equiv.symm_apply_apply] using member
  let labels : Fin (11*N) × Fin 2 ≃ Fin ((11*N)*2) := finProdFinEquiv
  let isLong (g : Fin (11*N)) : Bool := decide ((ownerNames.symm g).1.val<60)
  let complete := supportTemplateRows (oppositeRows 120) embed
  let paths (i : Fin ((11*N)*2)) :=
    (clippedReverseTemplate (isLong (labels.symm i).1) (labels.symm i).2).map (embed (labels.symm i).1)
  have sub (i) : (paths i).Sublist (complete i) := List.filter_sublist.map _
  have simpleAll (i) : (complete i).Nodup := (oppositeRows_simple 120 _).map (embed _).injective
  have simple (i) : (paths i).Nodup := (sub i).nodup (simpleAll i)
  have fullAll : BridgeFree (Before complete) 5 := supportTemplateRows_fullFree
    (oppositeRows 120) embed supports (oppositeRows_simple 120) (oppositeRows_bridge_free 120 5) on girth
  have full : BridgeFree (Before paths) 5 := by
    intro d short
    exact ⟨fun b => (fullAll short).false (b.mapPaths id Function.injective_id
      (fun i _ _ => listBefore_of_sublist (simpleAll i) (sub i)))⟩
  have lengthRow (g : Fin (11*N)) (side : Fin 2) :
      (paths (labels (g,side))).length = if (ownerNames.symm g).1.val<60 then 120 else 10 := by
    simp [paths,isLong,clippedReverseTemplate_length]
  have mass : (∑ i, (paths i).length)=440*N := by
    calc
      _ = ∑ a : Fin (11*N) × Fin 2, (paths (labels a)).length :=
        (Equiv.sum_comp labels (fun i => (paths i).length)).symm
      _ = 2*(∑ g : Fin (11*N), (if (ownerNames.symm g).1.val<60 then 120 else 10 : ℕ)) := by
        rw [Fintype.sum_prod_type]
        simp only [lengthRow,Fin.sum_univ_two,Nat.two_mul,sum_add_distrib]
      _ = 2*(∑ a : Fin 660 × G, (if a.1.val<60 then 120 else 10 : ℕ)) := by
        exact congrArg (fun z : ℕ => 2*z)
          (Equiv.sum_comp ownerNames.symm (fun a : Fin 660 × G => if a.1.val<60 then 120 else 10))
      _ = _ := by
        rw [Fintype.sum_prod_type]
        have inner (u : Fin 660) : (∑ _ : G, (if u.val<60 then 120 else 10 : ℕ)) =
            Q*(if u.val<60 then 120 else 10) := by simp [Q]
        rw [sum_congr rfl (fun u _ => inner u),← mul_sum,longShortOwnerLength_sum]
        dsimp [N]
        ring
  let longOwner (g : Fin N) := ownerNames
    (Fin.castLE (by decide : 60≤660) (longNames.symm g).1,(longNames.symm g).2)
  have longOwnerInj : Function.Injective longOwner := by
    intro i j eq
    have same := ownerNames.injective eq
    apply longNames.symm.injective
    exact Prod.ext (Fin.ext (congrArg (fun v : Fin 660 × G => v.1.val) same)) (congrArg (fun v : Fin 660 × G => v.2) same)
  have longFull (g : Fin N) (side : Fin 2) :
      paths (labels (longOwner g,side))=(oppositeRows 120 side).map (embed (longOwner g)) := by
    have selected : isLong (longOwner g) = true := by
      simp [isLong,longOwner]
    simp only [paths,Equiv.symm_apply_apply,selected,clippedReverseTemplate,
      Bool.true_or]
    simp
  let pairs (g : Fin N) : LongReverseWidthPair paths :=
    { earlier := labels (longOwner g,0)
      later := labels (longOwner g,1)
      arrival := by change 0+2*(longOwner g).val<1+2*(longOwner g).val; omega
      embed := embed (longOwner g)
      forwardRow := longFull g 0
      reverseRow := longFull g 1 }
  have apart : Function.Injective (fun gx : Fin N × Fin 2 => (pairs gx.1).parent gx.2) := by
    have agrees (g : Fin N) (a : Fin 2) : (pairs g).parent a = labels (longOwner g,a) := by
      fin_cases a <;> rfl
    intro g h same
    change (pairs g.1).parent g.2 = (pairs h.1).parent h.2 at same
    rw [agrees,agrees] at same
    exact Prod.ext (longOwnerInj (congrArg Prod.fst (labels.injective same)))
      (congrArg (fun gh : Fin (11*N) × Fin 2 => gh.2) (labels.injective same))
  refine ⟨2*N,(11*N)*2,paths,by omega,by omega,?_,simple,full,?_⟩
  · rw [mass,max_eq_right (by omega : 2*N≤(11*N)*2)]
    omega
  · refine ⟨not_fittedPathReturnBudget_of_long_reverse_pairs paths simple pairs apart pos (by omega) mass,?_⟩
    let cleanEmbed (g : Fin N) := embed (longOwner g)
    let cleanSupports (g : Fin N) := supports (longOwner g)
    let clean := supportTemplateRows mirroredWidthTemplate cleanEmbed
    let cleanNames : Fin N × Fin 4 ≃ Fin (N*4) := finProdFinEquiv
    have cleanGirth : (10:ℕ∞)<(pathIncidenceGraph cleanSupports).egirth :=
      girth.trans_le (pathIncidenceGraph_egirth_le_of_embedding longOwner id
        longOwnerInj Function.injective_id (fun {_ _} present => present))
    have cleanSimple (i) : (clean i).Nodup :=
      (mirroredWidthTemplate_data.1 (cleanNames.symm i).2).2.1.map (cleanEmbed _).injective
    have cleanLength (i) : (clean i).length=60 := by
      change ((mirroredWidthTemplate (cleanNames.symm i).2).map (cleanEmbed (cleanNames.symm i).1)).length=60
      rw [List.length_map,(mirroredWidthTemplate_data.1 (cleanNames.symm i).2).1]
    have cleanSub (i) : ∃ j, (clean i).Sublist (paths j) := by
      let pair := cleanNames.symm i
      refine ⟨labels (longOwner pair.1,mirroredSide pair.2),?_⟩
      rw [longFull]
      exact (mirroredWidthTemplate_data.1 pair.2).2.2.map (cleanEmbed pair.1)
    have cleanFree : BridgeFree (Before clean) 5 := supportTemplateRows_fullFree
      mirroredWidthTemplate cleanEmbed cleanSupports (fun i => (mirroredWidthTemplate_data.1 i).2.1)
      mirroredWidthTemplate_full (fun g u => on (longOwner g) u) cleanGirth
    have degree (v : Fin (2*N)) : (occurrences (fun i => (clean i).toFinset) v).card=120 := by
      let decoded := vertexNames.symm v
      let perm (a : Fin 60) : G := reducedWordPermutation
        (finProdFinEquiv (Fin.castLE (by decide : 60≤660) a,decoded.1))
      let slotSet := occurrences (fun i => (mirroredWidthTemplate i).toFinset) decoded.1
      let make (x : Fin 60 × Fin 4) := cleanNames (longNames (x.1,perm x.1 * decoded.2),x.2)
      have makerInj : Function.Injective make := by
        intro a b eq
        have names := cleanNames.injective eq
        have longs := longNames.injective (congrArg Prod.fst names)
        exact Prod.ext (congrArg (fun y : Fin 60 × G => y.1) longs) (congrArg (fun y : Fin N × Fin 4 => y.2) names)
      have ownerDecode (g : Fin N) (u : Fin 120) :
          vertexNames.symm (cleanEmbed g u) =
            (u,reducedWordPermutation
              (finProdFinEquiv (Fin.castLE (by decide : 60≤660) (longNames.symm g).1,u))*
                (longNames.symm g).2) := by
        simp [cleanEmbed,embed,longOwner]
      have figure : occurrences (fun i => (clean i).toFinset) v =
          ((univ : Finset (Fin 60)).product slotSet).image make := by
        ext i
        constructor
        · intro occupied
          have onRow : v∈clean i := List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (clean j).toFinset)).mp occupied)
          let row := cleanNames.symm i
          change v∈(mirroredWidthTemplate row.2).map (cleanEmbed row.1) at onRow
          obtain ⟨u,localOn,identity⟩ := List.mem_map.mp onRow
          let g := longNames.symm row.1
          have coordinates := congrArg vertexNames.symm identity
          change vertexNames.symm (cleanEmbed row.1 u)=decoded at coordinates
          rw [ownerDecode] at coordinates
          have role : u=decoded.1 := congrArg Prod.fst coordinates
          subst u
          have eqGroup : g.2=perm g.1*decoded.2 := by
            have equation : perm g.1*g.2=decoded.2 := congrArg Prod.snd coordinates
            rw [← equation,← mul_assoc,reducedWordPermutation_square,one_mul]
          have ownerEq : longNames (g.1,perm g.1*decoded.2)=row.1 := by
            rw [← eqGroup]
            exact longNames.apply_symm_apply row.1
          exact mem_image.mpr ⟨(g.1,row.2),mem_product.mpr
            ⟨mem_univ _,mem_occurrences.mpr (List.mem_toFinset.mpr localOn)⟩,
            by change cleanNames (longNames (g.1,perm g.1*decoded.2),row.2)=i
               rw [ownerEq]
               exact cleanNames.apply_symm_apply i⟩
        · intro member
          obtain ⟨⟨a,j⟩,onSlots,eq⟩ := mem_image.mp member
          subst i
          have here : decoded.1∈mirroredWidthTemplate j :=
            List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (mirroredWidthTemplate j).toFinset)).mp (mem_product.mp onSlots).2)
          have lifted : cleanEmbed (longNames (a,perm a*decoded.2)) decoded.1=v := by
            apply vertexNames.symm.injective
            rw [ownerDecode,longNames.symm_apply_apply]
            change (decoded.1,perm a*(perm a*decoded.2))=decoded
            rw [← mul_assoc,reducedWordPermutation_square,one_mul]
          exact mem_occurrences.mpr (List.mem_toFinset.mpr (by
            change v∈(mirroredWidthTemplate (cleanNames.symm (make (a,j))).2).map
              (cleanEmbed (cleanNames.symm (make (a,j))).1)
            change v∈(mirroredWidthTemplate (cleanNames.symm
              (cleanNames (longNames (a,perm a*decoded.2),j))).2).map
                (cleanEmbed (cleanNames.symm (cleanNames (longNames (a,perm a*decoded.2),j))).1)
            rw [Equiv.symm_apply_apply]
            exact List.mem_map.mpr ⟨decoded.1,here,lifted⟩))
      rw [figure,card_image_of_injective _ makerInj]
      calc
        _ = ((univ : Finset (Fin 60)).card)*slotSet.card := card_product _ _
        _ = 120 := by rw [card_univ,Fintype.card_fin,show slotSet.card=2 from mirroredWidthTemplate_data.2 decoded.1]
    have cleanMass : (∑ i, (clean i).length)=240*N := by
      simp only [cleanLength,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      change N*4*60=240*N
      omega
    have positiveR : 0<(N:ℝ) := by exact_mod_cast pos
    have caps : frozenListCaps (2*N) ((11*N)*2) (∑ i, (paths i).length) clean := by
      unfold frozenListCaps
      simp only [degree,cleanLength,mass,Nat.cast_mul,Nat.cast_ofNat]
      constructor
      · intro v
        constructor
        · apply (div_le_iff₀ (by positivity)).mpr
          nlinarith
        · apply (le_div_iff₀ (by positivity)).mpr
          nlinarith
      · intro i
        constructor
        · apply (div_le_iff₀ (by positivity)).mpr
          nlinarith
        · apply (le_div_iff₀ (by positivity)).mpr
          nlinarith
    refine ⟨N*4,by omega,clean,cleanSub,cleanSimple,cleanFree,?_,caps⟩
    rw [mass,cleanMass]
    omega

end OnlineReachabilityPreservers
