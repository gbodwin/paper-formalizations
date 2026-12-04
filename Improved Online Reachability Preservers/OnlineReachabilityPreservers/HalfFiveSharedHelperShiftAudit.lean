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


section PrefixCleaning

private noncomputable abbrev PrefixInnerIndex := Fin (ownerCount*51)
noncomputable abbrev HelperPrefixRow := PrefixInnerIndex ×ₗ DenseHelperGroup
private noncomputable abbrev OuterOwner := LayeredOwner 16 (ownerCount*255) 10
noncomputable abbrev HelperPrefixVertex := OuterOwner × (Fin 102 ×ₗ SharedGroup)

private noncomputable def prefixInnerRow (i : PrefixInnerIndex) : HelperIndex :=
  let pair : Fin ownerCount × Fin 51 := finProdFinEquiv.symm i
  finProdFinEquiv (pair.1,prefixRow 0 pair.2)

private theorem prefixInnerRow_strictMono : StrictMono prefixInnerRow := by
  intro a b lt
  obtain ⟨⟨owner,x⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 51 ≃ PrefixInnerIndex).surjective a
  obtain ⟨⟨other,y⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 51 ≃ PrefixInnerIndex).surjective b
  change x.val+51*owner.val < y.val+51*other.val at lt
  simp only [prefixInnerRow,Equiv.symm_apply_apply]
  change 204+x.val+255*owner.val < 204+y.val+255*other.val
  omega

private noncomputable def prefixParent (i : HelperPrefixRow) : DenseHelperRow :=
  toLex (prefixInnerRow (ofLex i).1,(ofLex i).2)

private theorem prefixParent_strictMono : StrictMono prefixParent := by
  intro a b lt
  have h : (ofLex a).1 < (ofLex b).1 ∨
      (ofLex a).1 = (ofLex b).1 ∧ (ofLex a).2 < (ofLex b).2 := by
    apply Prod.Lex.toLex_lt_toLex.mp
    simpa only [toLex_ofLex] using lt
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact h.imp (fun less => prefixInnerRow_strictMono less)
    (fun ⟨eq,less⟩ => ⟨congrArg prefixInnerRow eq, less⟩)

private def prefixHelperProjection (v : Fin 102 ×ₗ SharedGroup) : HelperVertex :=
  toLex (⟨51+(ofLex v).1.val,by omega⟩,(ofLex v).2)

private theorem prefixHelperProjection_injective : Function.Injective prefixHelperProjection := by
  intro a b same
  apply ofLex.injective
  have left := congrArg (fun x : HelperVertex => (ofLex x).1.val) same
  change 51+(ofLex a).1.val = 51+(ofLex b).1.val at left
  exact Prod.ext (Fin.ext (by omega)) (congrArg (fun x : HelperVertex => (ofLex x).2) same)

private theorem prefixHelperProjection_range (v : HelperVertex) (low : 51 ≤ (ofLex v).1.val)
    (high : (ofLex v).1.val < 153) : v ∈ Set.range prefixHelperProjection := by
  refine ⟨toLex (⟨(ofLex v).1.val-51,by omega⟩,(ofLex v).2),?_⟩
  apply ofLex.injective
  refine Prod.ext (Fin.ext ?_) rfl
  change 51+((ofLex v).1.val-51) = (ofLex v).1.val
  omega

/-- Recover the original helper label from the smaller prefix alphabet. -/
def helperPrefixProjection (v : HelperPrefixVertex) : DenseHelperVertex :=
  (v.1,prefixHelperProjection v.2)

private theorem helperPrefixProjection_injective : Function.Injective helperPrefixProjection :=
  fun _ _ eq => Prod.ext (congrArg (fun v : DenseHelperVertex => v.1) eq)
    (prefixHelperProjection_injective (congrArg (fun v : DenseHelperVertex => v.2) eq))

private theorem prefixInner_at (g : Fin ownerCount) (j : Fin 51) :
    helperRows (prefixInnerRow (finProdFinEquiv (g,j))) =
      [helperLabel (ownerNumber.symm g) (start j),helperLabel (ownerNumber.symm g) (join j)] := by
  have index : prefixInnerRow (finProdFinEquiv (g,j)) = petalArrival (ownerNumber.symm g) (prefixRow 0 j) := by
    simp [prefixInnerRow,petalArrival]
  rw [index,helperRows_at]
  simp only [tile51,rows_prefix,List.map_cons,List.map_nil]

private theorem prefixInner_members_range (i : PrefixInnerIndex) {x : HelperVertex}
    (on : x ∈ helperRows (prefixInnerRow i)) : x ∈ Set.range prefixHelperProjection := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 51 ≃ PrefixInnerIndex).surjective i
  rw [prefixInner_at] at on
  rcases List.mem_cons.mp on with rfl | last
  · apply prefixHelperProjection_range
    · change 51 ≤ j.val+51
      omega
    · change j.val+51 < 153
      omega
  · obtain rfl := List.mem_singleton.mp last
    apply prefixHelperProjection_range
    · change 51 ≤ j.val+102
      omega
    · change j.val+102 < 153
      omega

private theorem helperPrefixRows_projection_range {i : HelperPrefixRow} {x : DenseHelperVertex}
    (on : x ∈ denseHelperRows (prefixParent i)) : x ∈ Set.range helperPrefixProjection := by
  obtain ⟨inner,owner⟩ := (rectangularLayeredRows_mem.mp on)
  obtain ⟨v,eq⟩ := prefixInner_members_range (ofLex i).1 inner
  exact ⟨(x.1,v),Prod.ext rfl eq⟩

/-- Keep every row in a prefix layer, with its labels reindexed into the prefix alphabet. -/
noncomputable def helperPrefixRows (i : HelperPrefixRow) : List HelperPrefixVertex :=
  (denseHelperRows (prefixParent i)).map (Function.invFun helperPrefixProjection)

theorem helperPrefixRows_project (i : HelperPrefixRow) :
    (helperPrefixRows i).map helperPrefixProjection = denseHelperRows (prefixParent i) := by
  rw [helperPrefixRows,List.map_map]
  conv_rhs => rw [← List.map_id (denseHelperRows _)]
  apply List.map_congr_left
  intro v on
  exact Function.invFun_eq (helperPrefixRows_projection_range on)

theorem helperPrefixRows_length (i : HelperPrefixRow) : (helperPrefixRows i).length = 32 := by
  simp only [helperPrefixRows,List.length_map,denseHelperRows_length]

theorem helperPrefixRows_nodup (i : HelperPrefixRow) : (helperPrefixRows i).Nodup :=
  List.Nodup.of_map helperPrefixProjection
    ((helperPrefixRows_project i).symm ▸ (denseHelperRows_spec.2.2.2.2.1 _).1)

theorem helperPrefixRows_distinct : Function.Injective helperPrefixRows := by
  intro i j eq
  have orig := congrArg (List.map helperPrefixProjection) eq
  rw [helperPrefixRows_project,helperPrefixRows_project] at orig
  exact prefixParent_strictMono.injective (denseHelperRows_spec.2.2.2.1 orig)

private def prefixRole (v : Fin 102 ×ₗ SharedGroup) : Fin 3 × Fin 51 :=
  let r : Fin 2 × Fin 51 := finProdFinEquiv.symm (ofLex v).1
  (r.1.succ,r.2)

private theorem prefixRole_color (v : Fin 102 ×ₗ SharedGroup) :
    (ofLex (prefixHelperProjection v)).1 = helperColor (prefixRole v) := by
  apply Fin.ext
  let e : Fin 2 × Fin 51 ≃ Fin 102 := finProdFinEquiv
  have eq := congrArg Fin.val (e.apply_symm_apply (ofLex v).1)
  change (e.symm (ofLex v).1).2.val +
      51*(e.symm (ofLex v).1).1.val = (ofLex v).1.val at eq
  change 51+(ofLex v).1.val = (e.symm (ofLex v).1).2.val +
      51*((e.symm (ofLex v).1).1.val+1)
  omega

private noncomputable def prefixArrival (v : Fin 102 ×ₗ SharedGroup) (a : Fin 4) :
    PrefixInnerIndex :=
  finProdFinEquiv (ownerNumber (rectangularOwner (prefixHelperProjection v) a), (prefixRole v).2)

private theorem prefixArrival_injective (v : Fin 102 ×ₗ SharedGroup) :
    Function.Injective (prefixArrival v) := by
  intro a b eq
  have owners := ownerNumber.injective (congrArg Prod.fst (finProdFinEquiv.injective eq))
  exact congrArg Prod.fst owners

private theorem prefixInner_mem (v : Fin 102 ×ₗ SharedGroup) (i : PrefixInnerIndex) :
    prefixHelperProjection v ∈ helperRows (prefixInnerRow i) ↔
      ∃ a : Fin 4, prefixArrival v a = i := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 51 ≃ PrefixInnerIndex).surjective i
  rw [prefixInner_at]
  let role := prefixRole v
  let x := prefixHelperProjection v
  let owner := ownerNumber.symm g
  have color := prefixRole_color v
  have inject : Function.Injective helperColor := fun _ _ eq =>
    finProdFinEquiv.injective (Fin.ext (congrArg (fun i : Fin 157 => i.val) eq))
  constructor
  · intro on
    have witness : ∃ t : Fin 3, helperLabel owner (some (t,j)) = x := by
      rcases List.mem_cons.mp on with first | last
      · exact ⟨1,first.symm⟩
      · exact ⟨2,(List.mem_singleton.mp last).symm⟩
    obtain ⟨t,eq⟩ := witness
    have same : (t,j) = role := inject
      ((congrArg (fun y : HelperVertex => (ofLex y).1) eq).trans color)
    have jEq := congrArg Prod.snd same
    have labelEq : helperLabel owner (some role) = x := by rwa [← same]
    have ownerEq := (helperLabel_eq_helper_iff x role color owner).mp labelEq
    refine ⟨owner.1,?_⟩
    apply congrArg (fun y : Fin ownerCount × Fin 51 => finProdFinEquiv y)
    exact Prod.ext (by rw [← ownerEq, Equiv.apply_symm_apply]) jEq.symm
  · rintro ⟨a,eq⟩
    have model := finProdFinEquiv.injective eq
    have first := congrArg Prod.fst model
    have second := congrArg Prod.snd model
    change ownerNumber (rectangularOwner x a) = g at first
    change role.2 = j at second
    have ownerEq : owner = rectangularOwner x a := by
      apply ownerNumber.injective
      rw [Equiv.apply_symm_apply, first]
    have labelEq := (helperLabel_eq_helper_iff x role color owner).mpr
      (by rw [ownerEq]; rfl)
    have roleVal : role.1 = 1 ∨ role.1 = 2 := by
      have positive : 0 < role.1.val := by
        let e : Fin 2 × Fin 51 ≃ Fin 102 := finProdFinEquiv
        change 0 < (e.symm (ofLex v).1).1.val+1
        omega
      by_cases h : role.1.val = 1
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases roleVal with firstRole | secondRole
    · apply List.mem_cons.mpr
      left
      change x = helperLabel owner (some (1,j))
      rw [← labelEq]
      exact congrArg (fun s : Fin 3 × Fin 51 => helperLabel owner (some s))
        (Prod.ext firstRole second)
    · apply List.mem_cons.mpr
      right
      apply List.mem_singleton.mpr
      change x = helperLabel owner (some (2,j))
      rw [← labelEq]
      exact congrArg (fun s : Fin 3 × Fin 51 => helperLabel owner (some s))
        (Prod.ext secondRole second)

private noncomputable def helperPrefixOuter (owner : OuterOwner) (i : PrefixInnerIndex) :
    HelperPrefixRow :=
  toLex (i, (ofLex (rectangularLayer owner (prefixInnerRow i))).2)

private theorem helperPrefixOuter_parent (owner : OuterOwner) (i : PrefixInnerIndex) :
    prefixParent (helperPrefixOuter owner i) = rectangularLayer owner (prefixInnerRow i) := rfl

private theorem helperPrefixRows_mem {owner : OuterOwner} {v : Fin 102 ×ₗ SharedGroup}
    {i : HelperPrefixRow} :
    (owner,v) ∈ helperPrefixRows i ↔
      prefixHelperProjection v ∈ helperRows (prefixInnerRow (ofLex i).1) ∧
      helperPrefixOuter owner (ofLex i).1 = i := by
  rw [← List.mem_map_of_injective helperPrefixProjection_injective,helperPrefixRows_project]
  change (owner,prefixHelperProjection v) ∈ denseHelperRows (prefixParent i) ↔ _
  rw [denseHelperRows,rectangularLayeredRows_mem]
  exact and_congr_right (fun _ => by
    change rectangularLayer owner (prefixInnerRow (ofLex i).1) = prefixParent i ↔ _
    rw [← helperPrefixOuter_parent]
    exact prefixParent_strictMono.injective.eq_iff)

private noncomputable def helperPrefixDegreeEmbedding (v : HelperPrefixVertex) :
    Fin 4 ↪ HelperPrefixRow :=
  ⟨fun a => helperPrefixOuter v.1 (prefixArrival v.2 a),
    fun _ _ eq => prefixArrival_injective v.2
      (congrArg (fun i : HelperPrefixRow => (ofLex i).1) eq)⟩

/-- A retained helper occurs in one prefix row per inner owner color. -/
theorem helperPrefixRows_degree (v : HelperPrefixVertex) :
    (occurrences (fun i => (helperPrefixRows i).toFinset) v).card = 4 := by
  classical
  have occ : occurrences (fun i => (helperPrefixRows i).toFinset) v =
      (univ : Finset (Fin 4)).map (helperPrefixDegreeEmbedding v) := by
    obtain ⟨owner,w⟩ := v
    ext i
    simp only [mem_occurrences,List.mem_toFinset,helperPrefixRows_mem,prefixInner_mem,
      mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,eq⟩,row⟩
      exact ⟨a, (congrArg (helperPrefixOuter owner) eq).trans row⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a,rfl⟩,rfl⟩
  rw [occ,card_map,card_univ,Fintype.card_fin]


set_option maxRecDepth 10000 in
/-- Keeping just the prefix rows retains a fifth of the incidences
while meeting both original budgets and the four original-average caps. -/
theorem helperPrefixRows_frozen :
    let n := Fintype.card DenseHelperVertex
    let p := Fintype.card DenseHelperRow
    let M := ∑ i, (denseHelperRows i).length
    Fintype.card HelperPrefixVertex ≤ n ∧ Fintype.card HelperPrefixRow ≤ p ∧
    5*(∑ i, (helperPrefixRows i).length) = M ∧ frozenListCaps n p M helperPrefixRows := by
  have inner : Fintype.card (Fin 102 ×ₗ SharedGroup) = 102*Fintype.card SharedGroup := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr
      (ofLex : (Fin 102 ×ₗ SharedGroup) ≃ Fin 102 × SharedGroup)
  have vertices : Fintype.card HelperPrefixVertex = 1632*helperScale := by
    simp only [HelperPrefixVertex,OuterOwner,LayeredOwner,Fintype.card_prod,Fintype.card_fin,inner]
    change _ = 1632*(Fintype.card SharedGroup*Fintype.card DenseHelperGroup)
    ring
  have families : Fintype.card HelperPrefixRow = 204*helperScale := by
    have rows : Fintype.card HelperPrefixRow =
        (ownerCount*51)*Fintype.card DenseHelperGroup := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr
        (ofLex : HelperPrefixRow ≃ Fin (ownerCount*51) × DenseHelperGroup)
    rw [rows]
    dsimp only [ownerCount,helperScale]
    ring
  have mass : (∑ i, (helperPrefixRows i).length) = 6528*helperScale := by
    simp only [helperPrefixRows_length,sum_const,card_univ,smul_eq_mul,families]
    ring
  dsimp only
  rw [denseHelper_vertex_count,denseHelper_row_count,denseHelper_mass,vertices,families,mass]
  refine ⟨Nat.mul_le_mul_right _ (by decide),Nat.mul_le_mul_right _ (by decide),by ring,?_⟩
  have realPos : 0 < (helperScale : ℝ) := Nat.cast_pos.mpr helperScale_pos
  constructor
  · intro v
    rw [helperPrefixRows_degree]
    push_cast
    constructor <;> (field_simp [realPos.ne']; nlinarith)
  · intro i
    rw [helperPrefixRows_length]
    push_cast
    constructor <;> (field_simp [realPos.ne']; nlinarith)


private theorem prefixTile_fullFree :
    BridgeFree (Before (fun j : Fin 51 => [start j,join j])) 5 := by
  have endpoints {j : Fin 51} {x y : Vertex 51}
      (step : Before (fun j : Fin 51 => [start j,join j]) j x y) :
      x = start j ∧ y = join j := by
    rcases List.mem_cons.mp step.1 with first | last
    · rcases List.mem_cons.mp step.2.1 with second | last
      · exact (by simpa only [first,second,lt_self_iff_false] using step.2.2 : False).elim
      · exact ⟨first,List.mem_singleton.mp last⟩
    · have first := List.mem_singleton.mp last
      rcases List.mem_cons.mp step.2.1 with second | last
      · have ne : start j ≠ join j := by simp [start,join]
        have impossible := step.2.2
        rw [first,second] at impossible
        simp [ne] at impossible
      · have second := List.mem_singleton.mp last
        exact (by simpa only [first,second,lt_self_iff_false] using step.2.2 : False).elim
  intro d _
  refine ⟨fun b => ?_⟩
  cases d with
  | zero =>
    have arc := (endpoints (b.arcStep 0)).1
    have river := (endpoints b.riverStep).1
    apply b.river_ne_arc 0
    have inject : Function.Injective (start (g := 51)) := fun _ _ e => by
      simpa [start] using e
    exact inject (river.symm.trans arc)
  | succ d =>
    let a : Fin (d+2) := 0
    let c : Fin (d+2) := 1
    have same : a.succ = c.castSucc := Fin.ext rfl
    have first := (endpoints (b.arcStep a)).2
    have second := (endpoints (b.arcStep c)).1
    rw [same,second] at first
    simp [start,join] at first

private theorem prefixInner_fullFree :
    BridgeFree (Before (fun i => helperRows (prefixInnerRow i))) 5 := by
  have repr : (fun i => helperRows (prefixInnerRow i)) =
      supportTemplateRows (fun j : Fin 51 => [start j,join j])
        (fun g => helperLabelEmbedding (ownerNumber.symm g)) := by
    funext i
    obtain ⟨⟨g,j⟩,rfl⟩ :=
      (finProdFinEquiv : Fin ownerCount × Fin 51 ≃ PrefixInnerIndex).surjective i
    rw [prefixInner_at]
    simp [supportTemplateRows,helperLabelEmbedding]
  rw [repr]
  refine supportTemplateRows_fullFree _ _ (fun g => rectangularLayeredOwnerSupport (ownerNumber.symm g))
    (fun i => by simp [start,join]) prefixTile_fullFree
    (fun g v => helperLabel_on_support (ownerNumber.symm g) v) ?_
  have bound := rectangularLayeredOwnerSupport_egirth (w := 4) (q := 157) (radius := 10) (by decide)
  simpa only using bound.trans_le (pathIncidenceGraph_egirth_le_of_embedding ownerNumber.symm
    id ownerNumber.symm.injective Function.injective_id (fun {_ _} on => on))

private noncomputable def helperPrefixOwnerSupport (owner : OuterOwner) : List HelperPrefixRow :=
  List.ofFn (helperPrefixOuter owner)

private theorem helperPrefixOwnerSupport_egirth :
    (10 : ℕ∞) < (pathIncidenceGraph helperPrefixOwnerSupport).egirth := by
  refine (rectangularLayeredOwnerSupport_egirth (w := 16) (q := ownerCount*255)
    (radius := 10) (by decide)).trans_le
    (pathIncidenceGraph_egirth_le_of_embedding id prefixParent Function.injective_id
      prefixParent_strictMono.injective ?_)
  intro owner i on
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp on
  rw [helperPrefixOuter_parent]
  exact rectangularLayeredOwnerSupport_mem.mpr rfl

set_option maxHeartbeats 1600000 in
/-- The kept rows exclude full bridges through five. The outer support
reduces a short bridge to one tile, whose prefix rows only go from starts to joins. -/
theorem helperPrefixRows_fullFree : BridgeFree (Before helperPrefixRows) 5 := by
  intro d fit
  refine ⟨fun b => ?_⟩
  let owner := (b.vertex 0).1
  have onSupport {i : HelperPrefixRow} {v : HelperPrefixVertex}
      (on : v ∈ helperPrefixRows i) : i ∈ helperPrefixOwnerSupport v.1 := by
    obtain ⟨a,w⟩ := v
    exact List.mem_ofFn.mpr ⟨(ofLex i).1,(helperPrefixRows_mem.mp on).2⟩
  have same := b.same_groups_of_high_girth_row_support Prod.fst helperPrefixOwnerSupport
    (fun {_ _} => onSupport) fit (by exact_mod_cast helperPrefixOwnerSupport_egirth)
  let parent := fun i : HelperPrefixRow => (ofLex i).1
  have row {i : HelperPrefixRow} {j : Fin (d+2)} (on : b.vertex j ∈ helperPrefixRows i) :
      helperPrefixOuter owner (parent i) = i := by
    change helperPrefixOuter (b.vertex 0).1 (parent i) = i
    rw [← same j]
    exact (helperPrefixRows_mem.mp on).2
  have lift {i : HelperPrefixRow} {a z : Fin (d+2)}
      (step : Before helperPrefixRows i (b.vertex a) (b.vertex z)) :
      Before (fun j => helperRows (prefixInnerRow j)) (parent i)
        (prefixHelperProjection (b.vertex a).2) (prefixHelperProjection (b.vertex z).2) := by
    have mapped := listBefore_map helperPrefixProjection
      ((helperPrefixRows_project i).symm ▸ (denseHelperRows_spec.2.2.2.2.1 _).1) step
    rw [funext helperPrefixRows_project] at mapped
    have pairs (u : Fin (d+2)) : helperPrefixProjection (b.vertex u) =
        (owner,prefixHelperProjection (b.vertex u).2) := Prod.ext (same u) rfl
    rw [pairs a,pairs z] at mapped
    exact rectangularLayeredRows_step_of_same_owner (tile := helperRows)
      (i := prefixParent i) helperRows_nodup mapped
  have arcs (i : Fin (d+1)) := row (b.arcStep i).1
  have river := row b.riverStep.1
  let localBridge : Bridge (Before (fun j => helperRows (prefixInnerRow j))) d :=
    ⟨(fun i => prefixHelperProjection (b.vertex i).2), parent ∘ b.arc, parent b.river,
      (fun {i j} eq => b.distinctVertices (Prod.ext ((same i).trans (same j).symm)
        (prefixHelperProjection_injective eq))),
      (fun {i j} eq => b.distinctArcs ((arcs i).symm.trans
        ((congrArg (helperPrefixOuter owner) eq).trans (arcs j)))),
      (fun i eq => b.river_ne_arc i (river.symm.trans
        ((congrArg (helperPrefixOuter owner) eq).trans (arcs i)))),
      lift b.riverStep, fun i => lift (b.arcStep i)⟩
  exact (prefixInner_fullFree fit).false localBridge

end PrefixCleaning


section PetalPacking

/-- Pair each petal's incoming and outgoing center incidences, by petal number.
The odd row positions enumerate the river and final singles in order. -/
def petalCenterGroup (slot : Fin 255) : Fin 4 :=
  if slot.val % 2 = 0 then ⟨(slot.val % 102)/26, by omega⟩
  else ⟨min (slot.val/50) 3, by omega⟩

theorem petalCenterGroup_pairs (j : Fin 51) :
    petalCenterGroup (inRow 0 j) = petalCenterGroup (outRow 0 j) := by
  revert j
  decide +kernel

theorem petalCenterGroup_count (a : Fin 4) :
    ((univ : Finset (Fin 255)).filter (fun i => i.val < 204 ∧ petalCenterGroup i = a)).card = 51 := by
  revert a
  decide +kernel

/-- Retain helpers on colors 12 through 152, and delete the first twelve
middle-helper layers. The center stays with each surviving row. -/
def packedPetalKeep : Vertex 51 → Bool
  | none => true
  | some (role, j) => if role.val = 0 then decide (12 ≤ j.val) else true

abbrev PackedPetalVertex := (Fin 3 × Fin 51) ⊕ Fin 4

def packedPetalLabel (i : Fin 255) : Vertex 51 → PackedPetalVertex
  | none => Sum.inr (petalCenterGroup i)
  | some role => Sum.inl role

def packedPetalRows (i : Fin 255) : List PackedPetalVertex :=
  ((rows 51 0 i).filter packedPetalKeep).map (packedPetalLabel i)

theorem packedPetalRows_lower (i : Fin 255) : 1 ≤ (packedPetalRows i).length := by
  revert i
  decide +kernel

theorem packedPetalRows_upper (i : Fin 255) : (packedPetalRows i).length ≤ 2 := by
  revert i
  decide +kernel

theorem packedPetalRows_sum : (∑ i, (packedPetalRows i).length) = 486 := by
  decide +kernel

private theorem tileStep_fromCenter {g pad : ℕ} {i : Fin (5*g+pad)} {x y : Vertex g}
    (step : TileStep i x y) (fromCenter : x = center g) :
    ∃ j : Fin g, i = outRow pad j ∧ y = middle j := by
  cases step
  case out j => exact ⟨j,rfl,rfl⟩
  all_goals simp [center,middle,start,join] at fromCenter

private theorem tileStep_fromMiddle {g pad : ℕ} {i : Fin (5*g+pad)} {x y : Vertex g}
    (step : TileStep i x y) {j : Fin g} (fromMiddle : x = middle j) : i = inRow pad j := by
  cases step
  case incoming k =>
    have eq : k = j := by simpa [middle] using fromMiddle
    rw [eq]
  all_goals simp [center,middle,start,join] at fromMiddle

private theorem tileCenterReturn {i j : Fin 255} {y : Vertex 51}
    (inPair : TileStep (pad := 0) i (center 51) y)
    (outPair : TileStep (pad := 0) j y (center 51)) :
    petalCenterGroup i = petalCenterGroup j := by
  obtain ⟨k,rfl,rfl⟩ := tileStep_fromCenter inPair rfl
  rw [tileStep_fromMiddle outPair rfl]
  exact (petalCenterGroup_pairs k).symm

abbrev PackedHelperVertex := (Fin 141 ×ₗ SharedGroup) ⊕ (HelperOwner × Fin 4)

private def packedAuxProjection (v : Fin 141 ×ₗ SharedGroup) : HelperVertex :=
  toLex (⟨12+(ofLex v).1.val, by omega⟩, (ofLex v).2)

private theorem packedAuxProjection_injective : Function.Injective packedAuxProjection := by
  intro a b eq
  apply ofLex.injective
  have cols := congrArg (fun x : HelperVertex => (ofLex x).1.val) eq
  have groups := congrArg (fun x : HelperVertex => (ofLex x).2) eq
  change 12+(ofLex a).1.val = 12+(ofLex b).1.val at cols
  exact Prod.ext (Fin.ext (by omega)) groups

private def packAuxLabel (owner : HelperOwner) (role : Fin 3 × Fin 51) :
    Fin 141 ×ₗ SharedGroup :=
  let v := helperLabel owner (some role)
  toLex (⟨(ofLex v).1.val-12, by
      change (finProdFinEquiv role : Fin 153).val-12 < 141
      have bound := (finProdFinEquiv role : Fin 153).isLt
      omega⟩, (ofLex v).2)

private def packedGlobalLabel (owner : HelperOwner) : PackedPetalVertex → PackedHelperVertex
  | Sum.inl role => Sum.inl (packAuxLabel owner role)
  | Sum.inr group => Sum.inr (owner,group)

def packedHelperProjection : PackedHelperVertex → HelperVertex
  | Sum.inl v => packedAuxProjection v
  | Sum.inr v => helperLabel v.1 none

noncomputable def packedHelperRows (i : HelperIndex) : List PackedHelperVertex :=
  let (a,j) : Fin ownerCount × Fin 255 := finProdFinEquiv.symm i
  (packedPetalRows j).map (packedGlobalLabel (ownerNumber.symm a))

private theorem packedHelperRows_at (owner : HelperOwner) (i : Fin 255) :
    packedHelperRows (petalArrival owner i) = (packedPetalRows i).map (packedGlobalLabel owner) := by
  simp [packedHelperRows,petalArrival]

private def keepHelper (v : HelperVertex) : Bool := decide (12 ≤ (ofLex v).1.val)

private theorem keepHelper_label (owner : HelperOwner) (x : Vertex 51) :
    keepHelper (helperLabel owner x) = packedPetalKeep x := by
  cases x with
  | none =>
    change decide (12 ≤ 153+owner.1.val) = true
    exact decide_eq_true (by omega)
  | some role =>
    change decide (12 ≤ (finProdFinEquiv role : Fin 153).val) =
      if role.1.val = 0 then decide (12 ≤ role.2.val) else true
    change decide (12 ≤ role.2.val+51*role.1.val) = _
    split <;> simp_all
    omega

private theorem packedHelperProjection_label (owner : HelperOwner) (slot : Fin 255)
    {v : Vertex 51} (keep : packedPetalKeep v = true) :
    packedHelperProjection (packedGlobalLabel owner (packedPetalLabel slot v)) = helperLabel owner v := by
  cases v with
  | none => rfl
  | some role =>
    apply ofLex.injective
    refine Prod.ext (Fin.ext ?_) rfl
    have low : 12 ≤ (ofLex (helperLabel owner (some role))).1.val := by
      simpa only [keepHelper,decide_eq_true_eq] using (keepHelper_label owner (some role)).trans keep
    change 12+((ofLex (helperLabel owner (some role))).1.val-12) = _
    omega

/-- Each inner row projects to its original order after the fixed helper deletion. -/
theorem packedHelperRows_project (i : HelperIndex) :
    (packedHelperRows i).map packedHelperProjection = (helperRows i).filter keepHelper := by
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 255 ≃ HelperIndex).surjective i
  let owner := ownerNumber.symm a
  have eq : (finProdFinEquiv (a,j) : HelperIndex) = petalArrival owner j := by simp [petalArrival,owner]
  rw [eq,packedHelperRows_at,helperRows_at,packedPetalRows,List.filter_map]
  simp only [List.map_map]
  have keep : keepHelper ∘ helperLabel owner = packedPetalKeep :=
    funext (keepHelper_label owner)
  rw [keep]
  apply List.map_congr_left
  intro v present
  exact packedHelperProjection_label owner j ((List.mem_filter.mp present).2)

theorem packedHelperRows_nodup (i : HelperIndex) : (packedHelperRows i).Nodup :=
  List.Nodup.of_map packedHelperProjection
    ((packedHelperRows_project i).symm ▸ (helperRows_nodup i).filter _)

private theorem packedHelperRows_step {i x y} (h : Before packedHelperRows i x y) :
    Before helperRows i (packedHelperProjection x) (packedHelperProjection y) := by
  have mapped := listBefore_map packedHelperProjection
    ((packedHelperRows_project i).symm ▸ (helperRows_nodup i).filter _) h
  rw [funext packedHelperRows_project] at mapped
  exact listBefore_of_sublist (helperRows_nodup i) List.filter_sublist mapped

private theorem packedHelperRows_center_mem {owner : HelperOwner} {a : Fin 4} {i : HelperIndex}
    (on : Sum.inr (owner,a) ∈ packedHelperRows i) :
    ∃ j : Fin 255, petalArrival owner j = i ∧ none ∈ tile51 j ∧ petalCenterGroup j = a := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 255 ≃ HelperIndex).surjective i
  let other := ownerNumber.symm g
  have index : (finProdFinEquiv (g,j) : HelperIndex) = petalArrival other j := by simp [petalArrival,other]
  rw [index,packedHelperRows_at,packedPetalRows,List.map_map] at on
  obtain ⟨v,yes,same⟩ := List.mem_map.mp on
  cases v with
  | some role => cases same
  | none =>
    obtain ⟨eq, copy⟩ := Prod.mk.inj (Sum.inr.inj same)
    subst owner
    exact ⟨j,index.symm,(List.mem_filter.mp yes).1,copy⟩

private theorem helperRows_before_at (owner : HelperOwner) {i : Fin 255} {x y : Vertex 51}
    (on : Before helperRows (petalArrival owner i) (helperLabel owner x) (helperLabel owner y)) :
    Before tile51 i x y := by
  let inverse := Function.invFun (helperLabel owner)
  have undo : Function.LeftInverse inverse (helperLabel owner) :=
    Function.leftInverse_invFun (helperLabel_injective owner)
  have row : (helperRows (petalArrival owner i)).map inverse = tile51 i := by
    rw [helperRows_at,List.map_map,show inverse ∘ helperLabel owner = id from funext undo,List.map_id]
  have lifted := listBefore_map inverse
    (row.symm ▸ (rows_nodup (g := 51) (pad := 0) i)) on
  unfold SourceAudit.BeforeIn at lifted ⊢
  simpa only [row,undo x,undo y] using lifted

set_option maxRecDepth 10000 in
/-- Only copied centers can project to a repeated vertex. Their two
opposite comparisons use the same petal and stay in the same copy. -/
theorem packedHelperRows_halfFree : HalfBridgeFree (Before packedHelperRows) 5 := by
  apply helperRows_halfFree.split_list_vertices_five_of_no_split_return packedHelperProjection
    (fun {_ _ _} => packedHelperRows_step)
  intro i j x y z first second eq
  cases x with
  | inl x =>
    cases z with
    | inl z => exact congrArg Sum.inl (packedAuxProjection_injective eq)
    | inr z =>
      have cols := congrArg (fun t : HelperVertex => (ofLex t).1.val) eq
      change 12+(ofLex x).1.val = 153+z.1.1.val at cols
      omega
  | inr x =>
    cases z with
    | inl z =>
      have cols := congrArg (fun t : HelperVertex => (ofLex t).1.val) eq
      change 153+x.1.1.val = 12+(ofLex z).1.val at cols
      omega
    | inr z =>
      obtain ⟨owner,a⟩ := x
      obtain ⟨other,b⟩ := z
      change helperLabel owner none = helperLabel other none at eq
      have owners := (helper_center_is_private eq).1
      subst other
      obtain ⟨i₀,rfl,_,aEq⟩ := packedHelperRows_center_mem first.1
      obtain ⟨j₀,rfl,_,bEq⟩ := packedHelperRows_center_mem second.2.1
      have left := packedHelperRows_step first
      have right := packedHelperRows_step second
      have member := left.2.1
      rw [helperRows_at] at member
      obtain ⟨v,_,label⟩ := List.mem_map.mp member
      have vLeft : Before tile51 i₀ (center 51) v := helperRows_before_at owner (by rwa [label])
      have vRight : Before tile51 j₀ v (center 51) := helperRows_before_at owner (by rwa [label])
      have paired := tileCenterReturn (tileStep_iff.mpr vLeft) (tileStep_iff.mpr vRight)
      exact congrArg (fun s => Sum.inr (owner,s)) (aEq.symm.trans (paired.trans bEq))

private theorem tile51_center_iff (j : Fin 255) : none ∈ tile51 j ↔ j.val < 204 := by
  revert j
  decide +kernel

private theorem packedHelperRows_center_iff {owner : HelperOwner} {a : Fin 4} {i : HelperIndex} :
    Sum.inr (owner,a) ∈ packedHelperRows i ↔
      ∃ j : Fin 255, j.val < 204 ∧ petalCenterGroup j = a ∧ petalArrival owner j = i := by
  constructor
  · intro on
    obtain ⟨j,row,center,group⟩ := packedHelperRows_center_mem on
    exact ⟨j,(tile51_center_iff j).mp center,group,row⟩
  · rintro ⟨j,bound,group,rfl⟩
    rw [packedHelperRows_at,packedPetalRows,List.map_map]
    exact List.mem_map.mpr ⟨none,List.mem_filter.mpr ⟨(tile51_center_iff j).mpr bound,rfl⟩,
      congrArg (fun b => Sum.inr (owner,b)) group⟩

private theorem packedHelperRows_center_degree (owner : HelperOwner) (a : Fin 4) :
    (occurrences (fun i => (packedHelperRows i).toFinset) (Sum.inr (owner,a))).card = 51 := by
  classical
  have matched : occurrences (fun i => (packedHelperRows i).toFinset) (Sum.inr (owner,a)) =
      ((univ : Finset (Fin 255)).filter (fun j => j.val < 204 ∧ petalCenterGroup j = a)).map
        (petalArrivalEmbedding owner) := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,packedHelperRows_center_iff,mem_map,
      mem_filter,mem_univ,true_and,petalArrivalEmbedding,Function.Embedding.coeFn_mk]
    exact exists_congr fun j => and_assoc.symm
  rw [matched,card_map,petalCenterGroup_count]

private theorem packedHelperRows_aux_mem (v : Fin 141 ×ₗ SharedGroup) (i : HelperIndex) :
    Sum.inl v ∈ packedHelperRows i ↔ packedAuxProjection v ∈ helperRows i := by
  constructor
  · intro on
    have mapped := List.mem_map_of_mem (f := packedHelperProjection) on
    rw [packedHelperRows_project] at mapped
    exact (List.mem_filter.mp mapped).1
  · intro on
    have kept : keepHelper (packedAuxProjection v) = true := by
      change decide (12 ≤ 12+(ofLex v).1.val) = true
      exact decide_eq_true (by omega)
    have target := List.mem_filter.mpr ⟨on,kept⟩
    rw [← packedHelperRows_project] at target
    obtain ⟨x,member,eq⟩ := List.mem_map.mp target
    cases x with
    | inl w =>
      obtain rfl := packedAuxProjection_injective eq
      exact member
    | inr w =>
      have color := congrArg (fun t : HelperVertex => (ofLex t).1.val) eq
      change 153+w.1.1.val = 12+(ofLex v).1.val at color
      omega

private theorem packedHelperRows_aux_degree (v : Fin 141 ×ₗ SharedGroup) :
    (occurrences (fun i => (packedHelperRows i).toFinset) (Sum.inl v)).card = 8 := by
  classical
  let x := packedAuxProjection v
  let c : Fin 153 := ⟨12+(ofLex v).1.val,by omega⟩
  let role : Fin 3 × Fin 51 := finProdFinEquiv.symm c
  have color : (ofLex x).1 = helperColor role := by
    change (ofLex x).1 = Fin.castLE _ (finProdFinEquiv role)
    rw [show (finProdFinEquiv role : Fin 153) = c from Equiv.apply_symm_apply _ _]
    rfl
  have matched : occurrences (fun i => (packedHelperRows i).toFinset) (Sum.inl v) =
      (univ : Finset (Fin 8)).map (helperArrivalEmbedding x role) := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,packedHelperRows_aux_mem,
      mem_map,mem_univ,true_and,helperArrivalEmbedding,Function.Embedding.coeFn_mk]
    exact helperRows_helper_mem x role color i
  rw [matched,card_map,card_univ,Fintype.card_fin]

theorem packedHelperRows_degree (v : PackedHelperVertex) :
    (occurrences (fun i => (packedHelperRows i).toFinset) v).card =
      (match v with | Sum.inl _ => 8 | Sum.inr _ => 51) := by
  rcases v with v | ⟨owner,a⟩
  · exact packedHelperRows_aux_degree v
  · exact packedHelperRows_center_degree owner a

private theorem packedHelperRows_length (i : HelperIndex) :
    1 ≤ (packedHelperRows i).length ∧ (packedHelperRows i).length ≤ 2 := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 255 ≃ HelperIndex).surjective i
  simp only [packedHelperRows,Equiv.symm_apply_apply,List.length_map]
  exact ⟨packedPetalRows_lower j,packedPetalRows_upper j⟩

private theorem packedHelperRows_mass : (∑ i, (packedHelperRows i).length) = 1944*Fintype.card SharedGroup := by
  calc
    _ = ∑ s : Fin ownerCount × Fin 255, (packedPetalRows s.2).length :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by
        obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv : Fin ownerCount × Fin 255 ≃ HelperIndex).surjective i
        simp only [packedHelperRows,Equiv.symm_apply_apply,List.length_map])
    _ = _ := by
      simp only [Fintype.sum_prod_type,packedPetalRows_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      dsimp only [ownerCount]
      ring

noncomputable abbrev DensePackedHelperVertex := LayeredOwner 16 (ownerCount*255) 10 × PackedHelperVertex

noncomputable local instance : DecidableEq DensePackedHelperVertex :=
  @instDecidableEqProd OuterOwner PackedHelperVertex
    (inferInstanceAs (DecidableEq OuterOwner)) (inferInstanceAs (DecidableEq PackedHelperVertex))

noncomputable def densePackedHelperRows : DenseHelperRow → List DensePackedHelperVertex :=
  rectangularLayeredRows packedHelperRows

/-- Projection recovers the original row with just the selected middle helpers removed. -/
theorem densePackedHelperRows_project (i : DenseHelperRow) :
    (densePackedHelperRows i).map (fun v => (v.1,packedHelperProjection v.2)) =
      (denseHelperRows i).filter (fun v => keepHelper v.2) := by
  simp only [densePackedHelperRows,denseHelperRows,rectangularLayeredRows,
    List.map_flatMap,List.filter_flatMap]
  apply congrArg (List.flatMap · (List.finRange 16))
  funext a
  simpa only [List.map_map,List.filter_map,Function.comp_def] using
    congrArg (List.map (fun v : HelperVertex => (rectangularOwner i a,v)))
      (packedHelperRows_project (ofLex i).1)

theorem densePackedHelperRows_halfFree : HalfBridgeFree (Before densePackedHelperRows) 5 :=
  rectangularLayeredRows_halfFree (w := 16) (radius := 10)
    packedHelperRows_nodup packedHelperRows_halfFree (by decide) (by decide)

theorem densePackedHelperRows_length (i : DenseHelperRow) :
    16 ≤ (densePackedHelperRows i).length ∧ (densePackedHelperRows i).length ≤ 32 := by
  rw [densePackedHelperRows,rectangularLayeredRows_length]
  obtain ⟨lo,hi⟩ := packedHelperRows_length (ofLex i).1
  exact ⟨by omega,by omega⟩

theorem densePackedHelperRows_nodup (i : DenseHelperRow) : (densePackedHelperRows i).Nodup :=
  rectangularLayeredRows_simple packedHelperRows_nodup i

theorem densePackedHelperRows_distinct : Function.Injective densePackedHelperRows :=
  rectangularLayeredRows_distinct
    (fun i empty => by have lo := (packedHelperRows_length i).1; rw [empty,List.length_nil] at lo; omega)
    (by decide) (by decide)

/-- The layered construction preserves the inner degree of each copied label. -/
theorem densePackedHelperRows_degree (v : DensePackedHelperVertex) :
    (occurrences (fun i => (densePackedHelperRows i).toFinset) v).card =
      (match v.2 with | Sum.inl _ => 8 | Sum.inr _ => 51) := by
  obtain ⟨owner,v⟩ := v
  rw [densePackedHelperRows,rectangularLayeredRows_occurrences,card_map,packedHelperRows_degree]

private theorem densePackedHelper_vertex_count :
    Fintype.card DensePackedHelperVertex = 2512*helperScale := by
  have inner : Fintype.card (Fin 141 ×ₗ SharedGroup) = 141*Fintype.card SharedGroup := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr
      (ofLex : (Fin 141 ×ₗ SharedGroup) ≃ Fin 141 × SharedGroup)
  simp only [DensePackedHelperVertex,LayeredOwner,PackedHelperVertex,HelperOwner,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,inner]
  change _ = 2512*(Fintype.card SharedGroup * Fintype.card DenseHelperGroup)
  ring

private theorem densePackedHelper_mass : (∑ i, (densePackedHelperRows i).length) = 31104*helperScale := by
  rw [densePackedHelperRows,rectangularLayeredRows_mass,packedHelperRows_mass]
  dsimp only [helperScale]
  ring

set_option maxRecDepth 10000 in
/-- Pairing opposite incidences in nonconsecutive degree blocks and deleting
twelve helper layers keeps eighty-one eighty-fifths of the original mass. -/
theorem densePackedHelperRows_frozen :
    let n := Fintype.card DenseHelperVertex
    let p := Fintype.card DenseHelperRow
    let M := ∑ i, (denseHelperRows i).length
    Fintype.card DensePackedHelperVertex = n ∧
    85*(∑ i, (densePackedHelperRows i).length) = 81*M ∧
    frozenListCaps n p M densePackedHelperRows := by
  dsimp only
  rw [denseHelper_vertex_count,densePackedHelper_vertex_count,denseHelper_row_count,
    denseHelper_mass,densePackedHelper_mass]
  refine ⟨rfl,by ring,?_⟩
  have pos : 0 < (helperScale : ℝ) := Nat.cast_pos.mpr helperScale_pos
  constructor
  · intro v
    rw [densePackedHelperRows_degree]
    rcases v with ⟨owner,v | v⟩ <;> push_cast <;>
      constructor <;> (field_simp [pos.ne']; nlinarith)
  · intro i
    obtain ⟨lo,hi⟩ := densePackedHelperRows_length i
    have low : (16 : ℝ) ≤ (densePackedHelperRows i).length := by exact_mod_cast lo
    have high : ((densePackedHelperRows i).length : ℝ) ≤ 32 := by exact_mod_cast hi
    push_cast
    have len1 : (32640*(helperScale : ℝ))/(4*(1020*(helperScale : ℝ))) = 8 := by field_simp [pos.ne']; ring
    have len2 : (4*(32640*(helperScale : ℝ)))/(1020*(helperScale : ℝ)) = 128 := by field_simp [pos.ne']; ring
    rw [Nat.cast_mul] at len1 len2
    rw [len1,len2]
    exact ⟨by linarith,by linarith⟩

end PetalPacking

end SharedTerminalTile
end OnlineReachabilityPreservers
