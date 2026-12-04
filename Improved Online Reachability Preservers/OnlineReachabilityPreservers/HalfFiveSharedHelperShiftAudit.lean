import OnlineReachabilityPreservers.HalfFiveSharedTerminalShiftAudit
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Share the auxiliary vertices of a tile across owner colors. -/

namespace OnlineReachabilityPreservers
namespace SharedTerminalTile

open Finset
open scoped Prod.Lex
local notation "Before" => SourceAudit.BeforeIn

abbrev SharedGroup := RectangularSupportGroup 4 157 10
abbrev HelperOwner := LayeredOwner 4 157 10
abbrev HelperVertex := LayeredRow 4 157 10

noncomputable local instance : Fintype SharedGroup := by
  classical
  let _ := Fintype.ofFinite (ReducedWordBall (4*157) 10)
  exact inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (4*157) 10)))

noncomputable local instance : LinearOrder SharedGroup :=
  LinearOrder.lift' (Fintype.equivFin SharedGroup) (Fintype.equivFin SharedGroup).injective

private noncomputable abbrev ownerCount := 4*Fintype.card SharedGroup
private noncomputable abbrev HelperIndex := Fin (ownerCount*255)

private noncomputable def ownerNumber : HelperOwner ≃ Fin ownerCount :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin SharedGroup)).trans finProdFinEquiv

private abbrev tile51 : Fin 255 → List (Vertex 51) := rows 51 0

private def helperColor (v : Fin 3 × Fin 51) : Fin 157 :=
  Fin.castLE (by decide : 153 ≤ 157) (finProdFinEquiv v)

private def centerColor (a : Fin 4) : Fin 157 :=
  ⟨153+a.val,by omega⟩

/-- Each owner gets a center on the layer reserved for its owner color.
The remaining 153 layers encode the three private roles of each petal. -/
def helperLabel (owner : HelperOwner) : Vertex 51 → HelperVertex
  | none => rectangularLayer owner (centerColor owner.1)
  | some v => rectangularLayer owner (helperColor v)

theorem helperLabel_injective (owner : HelperOwner) : Function.Injective (helperLabel owner) := by
  intro x y eq
  have colors := congrArg (fun i : HelperVertex => (ofLex i).1.val) eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v =>
      change 153+owner.1.val = (finProdFinEquiv v : Fin 153).val at colors
      omega
  | some u =>
    cases y with
    | none =>
      change (finProdFinEquiv u : Fin 153).val = 153+owner.1.val at colors
      omega
    | some v =>
      change (finProdFinEquiv u : Fin 153).val = (finProdFinEquiv v : Fin 153).val at colors
      exact congrArg some (finProdFinEquiv.injective (Fin.ext colors))

private def helperLabelEmbedding (owner : HelperOwner) : Vertex 51 ↪ HelperVertex :=
  ⟨helperLabel owner, helperLabel_injective owner⟩

private theorem helperLabel_on_support (owner : HelperOwner) (x : Vertex 51) :
    helperLabel owner x ∈ rectangularLayeredOwnerSupport owner := by
  apply rectangularLayeredOwnerSupport_mem.mpr
  cases x <;> rfl

private theorem helper_center_is_private {a b : HelperOwner} {v : Vertex 51}
    (same : helperLabel a none = helperLabel b v) :
    a = b ∧ v = none := by
  cases v with
  | none =>
    have color := congrArg (fun i : HelperVertex => (ofLex i).1.val) same
    change 153+a.1.val = 153+b.1.val at color
    have eq : a.1 = b.1 := Fin.ext (by omega)
    refine ⟨?_,rfl⟩
    calc
      a = rectangularOwner (helperLabel a none) a.1 := (rectangularOwner_layer a _).symm
      _ = rectangularOwner (helperLabel b none) b.1 := by rw [same,eq]
      _ = b := rectangularOwner_layer b _

  | some y =>
    have color := congrArg (fun i : HelperVertex => (ofLex i).1.val) same
    change 153+a.1.val = (finProdFinEquiv y : Fin 153).val at color
    omega

noncomputable def helperRows : HelperIndex → List HelperVertex :=
  supportTemplateRows tile51 (fun g => helperLabelEmbedding (ownerNumber.symm g))

theorem helperRows_halfFree : HalfBridgeFree (Before helperRows) 5 := by
  apply supportTemplateRows_halfFree (supports := fun g => rectangularLayeredOwnerSupport (ownerNumber.symm g))
  · exact fun i => rows_nodup (g := 51) (pad := 0) i
  · exact rows_halfFree 51 0 5
  · exact fun g v => helperLabel_on_support (ownerNumber.symm g) v
  · have bound := rectangularLayeredOwnerSupport_egirth (w := 4) (q := 157) (radius := 10) (by decide)
    simpa only using bound.trans_le (pathIncidenceGraph_egirth_le_of_embedding ownerNumber.symm
      id ownerNumber.symm.injective Function.injective_id (fun {_ _} on => on))

private noncomputable def petalArrival (owner : HelperOwner) (i : Fin 255) : HelperIndex :=
  finProdFinEquiv (ownerNumber owner,i)

private theorem petalArrival_injective (owner : HelperOwner) : Function.Injective (petalArrival owner) :=
  fun _ _ eq => congrArg Prod.snd (finProdFinEquiv.injective eq)

private theorem helperRows_at (owner : HelperOwner) (i : Fin 255) :
    helperRows (petalArrival owner i) = (tile51 i).map (helperLabel owner) := by
  unfold helperRows petalArrival supportTemplateRows
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem helperRows_nodup (i : HelperIndex) : (helperRows i).Nodup := by
  obtain ⟨pair,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨g,c⟩ := pair
  let owner := ownerNumber.symm g
  have eq : (finProdFinEquiv (g,c) : HelperIndex) = petalArrival owner c := by
    simp [petalArrival,owner]
  rw [eq,helperRows_at]
  exact (rows_nodup (g := 51) (pad := 0) c).map (helperLabel_injective owner)

private theorem petalArrival_lt_same (owner : HelperOwner) {i j : Fin 255} :
    petalArrival owner i < petalArrival owner j ↔ i < j := by
  change i.val+255*(ownerNumber owner).val < j.val+255*(ownerNumber owner).val ↔ i.val < j.val
  omega


private theorem petalArrival_lt_owner {a b : HelperOwner} (h : a.1 < b.1) (r s : Fin 255) :
    petalArrival a r < petalArrival b s := by
  let H := Fintype.card SharedGroup
  let x := Fintype.equivFin SharedGroup a.2
  let y := Fintype.equivFin SharedGroup b.2
  have hi : a.1.val+1 ≤ b.1.val := h
  have number : (ownerNumber a).val < (ownerNumber b).val := by
    change x.val+H*a.1.val < y.val+H*b.1.val
    calc
      _ < H+H*a.1.val := Nat.add_lt_add_right x.isLt _
      _ = H*(a.1.val+1) := by ring
      _ ≤ H*b.1.val := Nat.mul_le_mul_left _ hi
      _ ≤ _ := Nat.le_add_left _ _
  change r.val+255*(ownerNumber a).val < s.val+255*(ownerNumber b).val
  omega

private theorem helperLabel_eq_helper_iff (v : HelperVertex) (role : Fin 3 × Fin 51)
    (atColor : (ofLex v).1 = helperColor role) (owner : HelperOwner) :
    helperLabel owner (some role) = v ↔ owner = rectangularOwner v owner.1 := by
  constructor
  · intro same
    have other := congrArg (fun r => rectangularOwner r owner.1) same
    simpa only [helperLabel,rectangularOwner_layer] using other
  · intro same
    change rectangularLayer owner (helperColor role) = v
    rw [← atColor]
    conv_lhs => rw [same]
    exact rectangularLayer_owner v owner.1

private def auxArrivals (role : Fin 3 × Fin 51) (b : Fin 2) : Fin 255 :=
  let j := role.2
  if role.1 = 0 then
    if b = 0 then inRow 0 j else outRow 0 j
  else if role.1 = 1 then
    if b = 0 then riverRow 0 j else prefixRow 0 j
  else
    if b = 0 then finalRow 0 j else prefixRow 0 j

private theorem auxArrivals_strictMono (role : Fin 3 × Fin 51) : StrictMono (auxArrivals role) := by
  intro a b lt
  have zero : a = 0 := Fin.ext (by have earlier : a.val < b.val := lt; omega)
  have one : b = 1 := Fin.ext (by have earlier : a.val < b.val := lt; omega)
  subst a b
  obtain ⟨t,j⟩ := role
  by_cases first : t = 0
  · simp only [auxArrivals,first,ite_true,one_ne_zero,ite_false]
    change 2*j.val < 2*51+2*j.val
    omega
  by_cases second : t = 1
  · simp only [auxArrivals,second,ite_true,one_ne_zero,ite_false]
    change 2*j.val+1 < 4*51+j.val
    omega
  · simp only [auxArrivals,first,second,ite_true,one_ne_zero,ite_false]
    change 2*51+2*j.val+1 < 4*51+j.val
    omega

private theorem tile_aux_mem (role : Fin 3 × Fin 51) (i : Fin 255) :
    some role ∈ tile51 i ↔ ∃ b : Fin 2, i = auxArrivals role b := by
  obtain ⟨a,j⟩ := role
  fin_cases a
  · change middle j ∈ rows 51 0 i ↔ _
    rw [middle_mem]
    constructor
    · rintro (h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨k,h⟩
      fin_cases k
      · exact Or.inl h
      · exact Or.inr h
  · change start j ∈ rows 51 0 i ↔ _
    rw [start_mem]
    constructor
    · rintro (h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨k,h⟩
      fin_cases k
      · exact Or.inl h
      · exact Or.inr h
  · change join j ∈ rows 51 0 i ↔ _
    rw [join_mem]
    constructor
    · rintro (h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨k,h⟩
      fin_cases k
      · exact Or.inl h
      · exact Or.inr h

private noncomputable def helperArrival (v : HelperVertex) (role : Fin 3 × Fin 51)
    (slot : Fin 8) : HelperIndex :=
  let ab : Fin 4 × Fin 2 := finProdFinEquiv.symm slot
  petalArrival (rectangularOwner v ab.1) (auxArrivals role ab.2)

private theorem helperArrival_at (v : HelperVertex) (role : Fin 3 × Fin 51)
    (a : Fin 4) (b : Fin 2) :
    helperArrival v role (finProdFinEquiv (a,b)) =
      petalArrival (rectangularOwner v a) (auxArrivals role b) := by
  simp only [helperArrival,Equiv.symm_apply_apply]

private theorem helperArrival_strictMono (v : HelperVertex) (role : Fin 3 × Fin 51) :
    StrictMono (helperArrival v role) := by
  intro i j lt
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective j
  change b.val+2*a.val < d.val+2*c.val at lt
  rw [helperArrival_at,helperArrival_at]
  by_cases earlier : a < c
  · exact petalArrival_lt_owner earlier _ _
  · have eq : a = c := Fin.ext (by
      have later : c.val ≤ a.val := (le_of_not_gt earlier)
      omega)
    subst c
    exact (petalArrival_lt_same _).mpr
      (auxArrivals_strictMono role (show b.val < d.val by omega))

private noncomputable def helperArrivalEmbedding (v : HelperVertex) (role : Fin 3 × Fin 51) :
    Fin 8 ↪ HelperIndex :=
  ⟨helperArrival v role,(helperArrival_strictMono v role).injective⟩

private theorem helperRows_helper_mem (v : HelperVertex) (role : Fin 3 × Fin 51)
    (atColor : (ofLex v).1 = helperColor role) (i : HelperIndex) :
    v ∈ helperRows i ↔ ∃ t : Fin 8, helperArrival v role t = i := by
  constructor
  · intro present
    obtain ⟨⟨g,c⟩,rfl⟩ := finProdFinEquiv.surjective i
    let owner := ownerNumber.symm g
    have index : (finProdFinEquiv (g,c) : HelperIndex) = petalArrival owner c := by
      simp [petalArrival,owner]
    rw [index,helperRows_at] at present
    obtain ⟨x,inTile,same⟩ := List.mem_map.mp present
    have sameColor := (congrArg (fun i : HelperVertex => (ofLex i).1) same).trans atColor
    have aux : x = some role := by
      cases x with
      | none =>
        have vals := congrArg Fin.val sameColor
        change 153+owner.1.val = (finProdFinEquiv role : Fin 153).val at vals
        omega
      | some y =>
        have vals := congrArg Fin.val sameColor
        exact congrArg some (finProdFinEquiv.injective (Fin.ext vals))
    subst x
    have sameOwner := (helperLabel_eq_helper_iff v role atColor owner).mp same
    obtain ⟨k,rfl⟩ := (tile_aux_mem role c).mp inTile
    refine ⟨finProdFinEquiv (owner.1,k),?_⟩
    rw [helperArrival_at,index]
    exact congrArg (fun g => petalArrival g (auxArrivals role k)) sameOwner.symm
  · rintro ⟨t,rfl⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective t
    rw [helperArrival_at,helperRows_at]
    refine List.mem_map.mpr ⟨some role,(tile_aux_mem role _).mpr ⟨b,rfl⟩,?_⟩
    exact (helperLabel_eq_helper_iff v role atColor (rectangularOwner v a)).mpr rfl

theorem helperArrival_rank {v : HelperVertex} {role : Fin 3 × Fin 51}
    (atColor : (ofLex v).1 = helperColor role) (t : Fin 8) :
    listVertexArrivalRank helperRows (helperArrival v role t) v = t.val := by
  classical
  let emb := helperArrivalEmbedding v role
  have predecessorsExact :
      predecessors (occurrences (fun i => (helperRows i).toFinset) v) (helperArrival v role t) =
        (Iio t).map emb := by
    ext i
    simp only [predecessors,mem_filter,mem_occurrences,List.mem_toFinset,
      helperRows_helper_mem v role atColor,mem_map,mem_Iio]
    constructor
    · rintro ⟨⟨u,rfl⟩,lt⟩
      exact ⟨u,(helperArrival_strictMono v role).lt_iff_lt.mp lt,rfl⟩
    · rintro ⟨u,lt,rfl⟩
      exact ⟨⟨u,rfl⟩,(helperArrival_strictMono v role) lt⟩
  rw [listVertexArrivalRank,predecessorsExact,card_map,Fin.card_Iio]


theorem helperRank_at_owner (owner : HelperOwner) (role : Fin 3 × Fin 51) (b : Fin 2) :
    listVertexArrivalRank helperRows (petalArrival owner (auxArrivals role b))
      (helperLabel owner (some role)) = b.val+2*owner.1.val := by
  have rank := helperArrival_rank (v := helperLabel owner (some role)) (role := role) rfl
    (finProdFinEquiv (owner.1,b))
  rw [helperArrival_at, show rectangularOwner (helperLabel owner (some role)) owner.1 = owner
    from rectangularOwner_layer owner (helperColor role)] at rank
  exact rank

private theorem helperRows_center_mem (owner : HelperOwner) (i : HelperIndex) :
    helperLabel owner none ∈ helperRows i ↔
      ∃ c : Fin 255, none ∈ tile51 c ∧ petalArrival owner c = i := by
  constructor
  · intro present
    obtain ⟨⟨g,c⟩,rfl⟩ := finProdFinEquiv.surjective i
    let other := ownerNumber.symm g
    have index : (finProdFinEquiv (g,c) : HelperIndex) = petalArrival other c := by
      simp [petalArrival,other]
    rw [index,helperRows_at] at present
    obtain ⟨x,on,image⟩ := List.mem_map.mp present
    obtain ⟨same,rfl⟩ := helper_center_is_private image.symm
    exact ⟨c,on,(congrArg (fun a => petalArrival a c) same).trans index.symm⟩
  · rintro ⟨c,on,rfl⟩
    rw [helperRows_at]
    exact List.mem_map_of_mem on

private noncomputable def petalArrivalEmbedding (owner : HelperOwner) : Fin 255 ↪ HelperIndex :=
  ⟨petalArrival owner, petalArrival_injective owner⟩

theorem centerRank_at_owner (owner : HelperOwner) (c : Fin 255) :
    listVertexArrivalRank helperRows (petalArrival owner c) (helperLabel owner none) =
      listVertexArrivalRank tile51 c none := by
  classical
  let emb := petalArrivalEmbedding owner
  have pred : predecessors (occurrences (fun i => (helperRows i).toFinset) (helperLabel owner none))
      (petalArrival owner c) =
    (predecessors (occurrences (fun i => (tile51 i).toFinset) (none : Vertex 51)) c).map emb := by
    ext i
    simp only [predecessors,mem_filter,mem_occurrences,List.mem_toFinset,helperRows_center_mem,mem_map]
    constructor
    · rintro ⟨⟨b,on,rfl⟩,lt⟩
      exact ⟨b,⟨on,(petalArrival_lt_same owner).mp lt⟩,rfl⟩
    · rintro ⟨b,⟨on,lt⟩,rfl⟩
      exact ⟨⟨b,on,rfl⟩,(petalArrival_lt_same owner).mpr lt⟩
  rw [listVertexArrivalRank,listVertexArrivalRank,pred,card_map]


private theorem helperTile_step (owner : HelperOwner) {i : Fin 255} {x y : Vertex 51}
    (h : Before tile51 i x y) :
    Before helperRows (petalArrival owner i) (helperLabel owner x) (helperLabel owner y) := by
  have mapped := (mappedTemplate_before_iff (helperLabelEmbedding owner)
    (rows_nodup (g := 51) (pad := 0) i)).mpr h
  simpa [SourceAudit.BeforeIn,helperRows_at,helperLabelEmbedding,tile51] using mapped

private noncomputable def helperPattern (owner : HelperOwner) (j : Fin 51) :
    HalfFiveTerminalPattern helperRows (helperLabel owner none) := by
  let p := primaryPattern 0 j
  let triple := (p.triangle.mapVertices (helperLabel owner) (helperLabel_injective owner)
      (fun _ _ _ h => helperTile_step owner h)).mapPaths (petalArrival owner)
        (petalArrival_injective owner) (fun _ _ _ h => h)
  exact {
    triangle := triple
    terminal := congrArg (helperLabel owner) p.terminal
    outRow := petalArrival owner p.outRow
    inRow := petalArrival owner p.inRow
    middle := helperLabel owner p.middle
    river_ne_out := fun eq => p.river_ne_out (petalArrival_injective owner eq)
    river_ne_in := fun eq => p.river_ne_in (petalArrival_injective owner eq)
    out_ne_arc := fun i eq => p.out_ne_arc i (petalArrival_injective owner eq)
    in_ne_arc := fun i eq => p.in_ne_arc i (petalArrival_injective owner eq)
    out_ne_in := fun eq => p.out_ne_in (petalArrival_injective owner eq)
    outStep := helperTile_step owner p.outStep
    inStep := helperTile_step owner p.inStep
    earlier := (petalArrival_lt_same owner).mpr p.earlier
  }

private def cutsHelperPair (shift : HelperVertex → ℕ) (owner : HelperOwner) (role : Fin 3 × Fin 51) : Prop :=
  let s := shift (helperLabel owner (some role))
  (2*owner.1.val+s)/51 ≠ (2*owner.1.val+1+s)/51

private def activeHelperPetal (shift : HelperVertex → ℕ) (owner : HelperOwner) (j : Fin 51) : Prop :=
  let s := shift (helperLabel owner none)
  (2*j.val+s)/51 = (2*j.val+1+s)/51

private theorem helper_active_needs_cut (shift : HelperVertex → ℕ)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths helperRows 51 shift)) 5)
    (owner : HelperOwner) (j : Fin 51) (active : activeHelperPetal shift owner j) :
    ∃ role : Fin 3, cutsHelperPair shift owner (role,j) := by
  classical
  by_contra! noCut
  let v := helperLabel owner none
  let phase := shift v
  let rank (i : HelperIndex) (x : HelperVertex) := (listVertexArrivalRank helperRows i x+shift x)/51
  let p := helperPattern owner j
  have noSplit (role : Fin 3) : rank (petalArrival owner (auxArrivals (role,j) 0)) (helperLabel owner (some (role,j))) =
      rank (petalArrival owner (auxArrivals (role,j) 1)) (helperLabel owner (some (role,j))) := by
    dsimp only [rank]
    rw [helperRank_at_owner, helperRank_at_owner]
    have equal := not_not.mp (noCut role)
    simpa only [Fin.val_zero,Fin.val_one,Nat.zero_add,Nat.add_comm 1 (2*owner.1.val)] using equal
  have ranked (i : Fin 255) (h : i.val ≤ 4*51) :
      rank (petalArrival owner i) v = (i.val+phase)/51 := by
    dsimp only [rank,v,phase]
    rw [centerRank_at_owner, show (none : Vertex 51) = center 51 by rfl, center_rank (g := 51) (pad := 0) i h]
  have inRank : rank (petalArrival owner (inRow 0 j)) v = (2*j.val+phase)/51 :=
    ranked _ (by change 2*j.val ≤ 4*51; omega)
  have riverRank : rank (petalArrival owner (riverRow 0 j)) v = (2*j.val+1+phase)/51 :=
    ranked _ (by change 2*j.val+1 ≤ 4*51; omega)
  have outRank : rank (petalArrival owner (outRow 0 j)) v = (2*j.val+phase)/51+2 := by
    rw [ranked _ (by change 2*51+2*j.val ≤ 4*51; omega)]
    change (102+2*j.val+phase)/51 = _
    omega
  have finalRank : rank (petalArrival owner (finalRow 0 j)) v = (2*j.val+1+phase)/51+2 := by
    rw [ranked _ (by change 2*51+2*j.val+1 ≤ 4*51; omega)]
    change (102+2*j.val+1+phase)/51 = _
    omega
  have activeEq : (2*j.val+phase)/51 = (2*j.val+1+phase)/51 := active
  have realized : p.Realized rank := by
    constructor
    · exact noSplit 1
    · exact (noSplit 2).symm
    · change rank (petalArrival owner (finalRow 0 j)) v = rank (petalArrival owner (outRow 0 j)) v
      rw [finalRank,outRank,activeEq]
    · exact (noSplit 0).symm
    · change rank (petalArrival owner (inRow 0 j)) v = rank (petalArrival owner (riverRow 0 j)) v
      rwa [inRank,riverRank]
    · change rank (petalArrival owner (finalRow 0 j)) v ≠ rank (petalArrival owner (riverRow 0 j)) v
      rw [finalRank,riverRank]
      omega
  exact p.realized_forbids_halfFive rank helperRows_nodup helperRows_halfFree realized
    ((shiftedListVertexPaths_halfFree_five_iff_ranked helperRows_nodup 51 shift).mp safe)


private noncomputable def activeHelperPetals (shift : HelperVertex → ℕ) (owner : HelperOwner) :
    Finset (Fin 51) := by
  classical
  exact univ.filter (activeHelperPetal shift owner)

private def activeAt51 (s : ℕ) : Finset (Fin 51) :=
  univ.filter (fun j => (2*j.val+s)/51 = (2*j.val+1+s)/51)

set_option maxRecDepth 10000 in
private theorem activeAt51_card (s : Fin 51) : (activeAt51 s.val).card = 50 := by
  have all : ∀ t : Fin 51, (activeAt51 t.val).card = 50 := by decide +kernel
  exact all s

private theorem activeHelperPetals_card (shift : HelperVertex → ℕ) (fit : ∀ v, shift v < 51)
    (owner : HelperOwner) : (activeHelperPetals shift owner).card = 50 := by
  have eq : activeHelperPetals shift owner = activeAt51 (shift (helperLabel owner none)) := by
    ext j
    simp [activeHelperPetals,activeAt51,activeHelperPetal]
  rw [eq]
  exact activeAt51_card ⟨_,fit _⟩

private def helpersEmbedding : (Fin 153 × SharedGroup) ↪ HelperVertex :=
  ⟨fun x => toLex (Fin.castLE (by decide : 153 ≤ 157) x.1, x.2),
    fun _ _ eq =>
      have pairs := toLex.injective eq
      Prod.ext (Fin.ext (congrArg (fun z : Fin 157 × SharedGroup => z.1.val) pairs)) (congrArg (fun z : Fin 157 × SharedGroup => z.2) pairs)⟩

private theorem helperLabel_in_helper_image (owner : HelperOwner) (role : Fin 3 × Fin 51) :
    helperLabel owner (some role) ∈ (univ : Finset (Fin 153 × SharedGroup)).map helpersEmbedding := by
  refine mem_map.mpr ⟨(finProdFinEquiv role,(ofLex (helperLabel owner (some role))).2),mem_univ _,?_⟩
  apply ofLex.injective
  exact Prod.ext rfl rfl

private theorem cutting_helper_pair_unique {shift : HelperVertex → ℕ}
    {a b : HelperOwner} {x y : Fin 3 × Fin 51}
    (cutA : cutsHelperPair shift a x) (cutB : cutsHelperPair shift b y)
    (same : helperLabel a (some x) = helperLabel b (some y)) : a = b ∧ x = y := by
  have colorEq := congrArg (fun v : HelperVertex => (ofLex v).1.val) same
  have labelsEq : x = y := finProdFinEquiv.injective (Fin.ext colorEq)
  have phaseEq := congrArg shift same
  dsimp [cutsHelperPair] at cutA cutB
  rw [← phaseEq] at cutB
  have firstEq : a.1 = b.1 := by
    apply Fin.ext
    omega
  have owners : a = b := by
    calc
      a = rectangularOwner (helperLabel a (some x)) a.1 := (rectangularOwner_layer a _).symm
      _ = rectangularOwner (helperLabel b (some y)) b.1 := by rw [same,firstEq]
      _ = b := rectangularOwner_layer b _
  exact ⟨owners,labelsEq⟩

/-- No shifted consecutive split at width 51 can keep every incidence
and preserve half-five exclusion in the shared-helper core. -/
theorem helperRows_no_safe_shift (shift : HelperVertex → ℕ) (fit : ∀ v, shift v < 51) :
    ¬ HalfBridgeFree (Before (shiftedListVertexPaths helperRows 51 shift)) 5 := by
  classical
  intro safe
  let active : Finset (HelperOwner × Fin 51) :=
    univ.biUnion fun owner => (activeHelperPetals shift owner).image (Prod.mk owner)
  have disjoint : ((univ : Finset HelperOwner) : Set HelperOwner).PairwiseDisjoint
      (fun owner => (activeHelperPetals shift owner).image (Prod.mk owner)) := by
    intro a _ b _ apart
    apply Finset.disjoint_left.mpr
    intro u inA inB
    obtain ⟨i,_,rfl⟩ := mem_image.mp inA
    obtain ⟨j,_,eq⟩ := mem_image.mp inB
    exact apart (congrArg Prod.fst eq).symm
  have activeCount : active.card = (4*Fintype.card SharedGroup)*50 := by
    rw [show active.card = ∑ owner : HelperOwner, ((activeHelperPetals shift owner).image (Prod.mk owner)).card
      from card_biUnion disjoint]
    have each (owner : HelperOwner) : ((activeHelperPetals shift owner).image (Prod.mk owner)).card = 50 :=
      (card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)).trans (activeHelperPetals_card shift fit owner)
    simp only [each,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  have site (p : active) : ∃ role : Fin 3, cutsHelperPair shift p.val.1 (role,p.val.2) := by
    obtain ⟨owner,_,on⟩ := mem_biUnion.mp p.property
    obtain ⟨j,live,eq⟩ := mem_image.mp on
    have found := helper_active_needs_cut shift safe owner j (mem_filter.mp live).2
    exact eq ▸ found
  choose role cut using site
  let charge (p : active) : HelperVertex := helperLabel p.val.1 (some (role p,p.val.2))
  have inj : Function.Injective charge := by
    intro p q eq
    have both := cutting_helper_pair_unique (cut p) (cut q) eq
    exact Subtype.ext (Prod.ext both.1 (congrArg (fun z : Fin 3 × Fin 51 => z.2) both.2))
  have count := card_le_card_of_injOn (s := active.attach) (t := univ.map helpersEmbedding) charge
    (fun p _ => helperLabel_in_helper_image _ _) (fun _ _ _ _ eq => inj eq)
  rw [card_attach,activeCount,card_map,card_univ,Fintype.card_prod,Fintype.card_fin] at count
  have positive : 0 < Fintype.card SharedGroup := Fintype.card_pos_iff.mpr ⟨1⟩
  have gt : 153*Fintype.card SharedGroup < 200*Fintype.card SharedGroup :=
    Nat.mul_lt_mul_of_pos_right (by decide) positive
  rw [show (4*Fintype.card SharedGroup)*50 = 200*Fintype.card SharedGroup by ring] at count
  exact gt.not_ge count


set_option maxRecDepth 10000 in
private theorem tile51_length (i : Fin 255) : (tile51 i).length = 2 := by
  have all : ∀ j : Fin 255, (tile51 j).length = 2 := by decide +kernel
  exact all i

private theorem helperRows_length (i : HelperIndex) : (helperRows i).length = 2 := by
  unfold helperRows supportTemplateRows
  rw [List.length_map, tile51_length]

private theorem helperRows_nonempty (i : HelperIndex) : helperRows i ≠ [] := by
  intro empty
  have length := helperRows_length i
  simp only [empty,List.length_nil] at length
  omega

private noncomputable abbrev DenseHelperGroup := RectangularSupportGroup 16 (ownerCount*255) 10
noncomputable abbrev DenseHelperRow := LayeredRow 16 (ownerCount*255) 10
noncomputable abbrev DenseHelperVertex := LayeredOwner 16 (ownerCount*255) 10 × HelperVertex

noncomputable local instance : Fintype DenseHelperGroup := by
  classical
  let _ := Fintype.ofFinite (ReducedWordBall (16*(ownerCount*255)) 10)
  exact inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (16*(ownerCount*255)) 10)))

noncomputable local instance : LinearOrder DenseHelperGroup :=
  LinearOrder.lift' (Fintype.equivFin DenseHelperGroup) (Fintype.equivFin DenseHelperGroup).injective

/-- Ordered layers glue copies of the obstructed helper core into
a dense system whose rows are distinct. -/
noncomputable def denseHelperRows : DenseHelperRow → List DenseHelperVertex :=
  rectangularLayeredRows helperRows

private noncomputable abbrev helperScale := Fintype.card SharedGroup * Fintype.card DenseHelperGroup

private theorem helperScale_pos : 0 < helperScale :=
  Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨1⟩) (Fintype.card_pos_iff.mpr ⟨1⟩)

private theorem denseHelper_vertex_count : Fintype.card DenseHelperVertex = 2512*helperScale := by
  have inner : Fintype.card HelperVertex = 157*Fintype.card SharedGroup := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr
      (ofLex : HelperVertex ≃ Fin 157 × SharedGroup)
  simp only [DenseHelperVertex,LayeredOwner,Fintype.card_prod,Fintype.card_fin,inner]
  change _ = 2512*(Fintype.card SharedGroup*Fintype.card DenseHelperGroup)
  ring

set_option maxRecDepth 10000 in
private theorem denseHelper_row_count : Fintype.card DenseHelperRow = 1020*helperScale := by
  have rows : Fintype.card DenseHelperRow =
      (ownerCount*255)*Fintype.card DenseHelperGroup := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr
      (ofLex : DenseHelperRow ≃ Fin (ownerCount*255) × DenseHelperGroup)
  rw [rows]
  dsimp only [ownerCount,helperScale]
  ring

theorem denseHelperRows_length (i : DenseHelperRow) : (denseHelperRows i).length = 32 := by
  rw [denseHelperRows,rectangularLayeredRows_length,helperRows_length]

private theorem denseHelper_mass : (∑ i, (denseHelperRows i).length) = 32640*helperScale := by
  simp only [denseHelperRows_length,sum_const,card_univ,smul_eq_mul,denseHelper_row_count]
  ring

/-- The outer layered family is dense, consists of distinct simple rows,
and preserves half-five exclusion at original widths 51 and 128. -/
theorem denseHelperRows_spec :
    let n := Fintype.card DenseHelperVertex
    let p := Fintype.card DenseHelperRow
    let M := ∑ i, (denseHelperRows i).length
    8*max n p < M ∧ 4*M/n = 51 ∧ 4*M/p = 128 ∧
    Function.Injective denseHelperRows ∧
    (∀ i, (denseHelperRows i).Nodup ∧ denseHelperRows i ≠ [] ∧ (denseHelperRows i).length ≤ 4*M/p) ∧
    HalfBridgeFree (Before denseHelperRows) 5 := by
  dsimp only
  rw [denseHelper_vertex_count,denseHelper_row_count,denseHelper_mass]
  have pLe : 1020*helperScale ≤ 2512*helperScale := Nat.mul_le_mul_right _ (by decide)
  have D : 4*(32640*helperScale)/(2512*helperScale) = 51 := by
    rw [← Nat.mul_assoc,Nat.mul_div_mul_right _ _ helperScale_pos]
  have L : 4*(32640*helperScale)/(1020*helperScale) = 128 := by
    rw [← Nat.mul_assoc,Nat.mul_div_mul_right _ _ helperScale_pos]
  refine ⟨?_,D,L,rectangularLayeredRows_distinct helperRows_nonempty (by decide) (by decide),?_,?_⟩
  · rw [max_eq_left pLe, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) helperScale_pos
  · intro i
    refine ⟨rectangularLayeredRows_simple helperRows_nodup i,?_⟩
    rw [L,denseHelperRows_length]
    refine ⟨?_,by decide⟩
    intro empty
    have length := denseHelperRows_length i
    simp only [empty,List.length_nil] at length
    omega
  · exact rectangularLayeredRows_halfFree helperRows_nodup helperRows_halfFree (by decide) (by decide)


private theorem mod_shift_preserves_half_bridge_freeness {I A : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq A] {paths : I → List A}
    (simple : ∀ i, (paths i).Nodup) {D k : ℕ} (positive : 0 < D) (shift : A → ℕ)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) k) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun x => shift x % D))) k := by
  let lift (x : A × ℕ) := (x.1,x.2+shift x.1/D)
  have injective : Function.Injective lift := by
    rintro ⟨v,a⟩ ⟨w,b⟩ eq
    have same : v=w := congrArg Prod.fst eq
    subst w
    have blocks : a+shift v/D = b+shift v/D := congrArg (fun x : A × ℕ => x.2) eq
    exact Prod.ext rfl (Nat.add_right_cancel blocks)
  have rank (i : I) (v : A) :
      (listVertexArrivalRank paths i v+shift v)/D =
        (listVertexArrivalRank paths i v+shift v%D)/D+shift v/D := by
    have decomp := Nat.mod_add_div (shift v) D
    rw [show listVertexArrivalRank paths i v+shift v =
        (listVertexArrivalRank paths i v+shift v%D)+D*(shift v/D) by omega,
      Nat.add_mul_div_left _ _ positive]
  have mapped (i : I) :
      (shiftedListVertexPaths paths D (fun x => shift x%D) i).map lift =
        shiftedListVertexPaths paths D shift i := by
    simp only [shiftedListVertexPaths,List.map_map,Function.comp_def,lift]
    exact congrArg (fun f => (paths i).map f) (funext fun v => Prod.ext rfl (rank i v).symm)
  have step {i x y} (h : Before (shiftedListVertexPaths paths D (fun x => shift x%D)) i x y) :
      Before (shiftedListVertexPaths paths D shift) i (lift x) (lift y) := by
    have noDup : (shiftedListVertexPaths paths D shift i).Nodup :=
      (simple i).map (fun _ _ eq => congrArg Prod.fst eq)
    have old := listBefore_map lift ((mapped i).symm ▸ noDup) h
    rwa [funext mapped] at old
  exact fun _ fit b earlier => safe fit (b.mapVertices lift injective (fun _ _ _ => step)) earlier

/-- At its actual original degree width, the dense, distinct example
has no exclusion-preserving shifted split, for any copy budget. -/
theorem denseHelperRows_no_safe_shift (shift : DenseHelperVertex → ℕ) :
    ¬ HalfBridgeFree (Before (shiftedListVertexPaths denseHelperRows
      (4*(∑ i, (denseHelperRows i).length)/Fintype.card DenseHelperVertex) shift)) 5 := by
  have D := denseHelperRows_spec.2.1
  change 4*(∑ i, (denseHelperRows i).length)/Fintype.card DenseHelperVertex = 51 at D
  rw [D]
  intro safe
  have normalized := mod_shift_preserves_half_bridge_freeness (paths := denseHelperRows)
    (fun i => (denseHelperRows_spec.2.2.2.2.1 i).1) (by decide : 0 < 51) shift safe
  let owner : LayeredOwner 16 (ownerCount*255) 10 := (0,1)
  exact helperRows_no_safe_shift (fun v => shift (owner,v)%51) (fun v => Nat.mod_lt _ (by decide))
    (rectangularLayeredRows_shifted_halfFree_local helperRows_nodup 51 (fun v => shift v%51)
      normalized owner)

end SharedTerminalTile
end OnlineReachabilityPreservers
