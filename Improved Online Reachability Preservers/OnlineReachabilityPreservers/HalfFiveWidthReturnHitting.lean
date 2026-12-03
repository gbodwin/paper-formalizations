import OnlineReachabilityPreservers.FourPointHittingBound
import OnlineReachabilityPreservers.HalfFiveSupportedWidthCuts

/-! Repair a supported width crossing by deleting any of its four incidences. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

private theorem widthReturnCells_card {J V P : Type*} [DecidableEq J] [DecidableEq V]
    (parent : J → P) {a b c d : J × V}
    (apart : parent a.1≠parent b.1) (left : parent c.1=parent a.1)
    (right : parent d.1=parent b.1) (corner : a.2=b.2) (witness : c.2=d.2)
    (labels : a.2≠c.2) : ({a,b,c,d} : Finset (J × V)).card=4 := by
  have ab : a≠b := fun e => apart (congrArg (parent ∘ Prod.fst) e)
  have ac : a≠c := fun e => labels (congrArg Prod.snd e)
  have ad : a≠d := fun e => apart ((congrArg (parent ∘ Prod.fst) e).trans right)
  have bc : b≠c := fun e => apart ((congrArg (parent ∘ Prod.fst) e).trans left).symm
  have bd : b≠d := fun e => labels (corner.trans ((congrArg Prod.snd e).trans witness.symm))
  have cd : c≠d := fun e => apart (left.symm.trans ((congrArg (parent ∘ Prod.fst) e).trans right))
  simp [ab,ac,ad,bc,bd,cd]

/-- Any supported crossing with both corners present has a certificate
consisting of exactly four different occupied incidences. -/
theorem SupportedWidthConflict.exists_return_cells {n p D L : ℕ}
    {paths : Fin p → List (Fin n)} {B : Finset (ListBlockIndex paths L)}
    {support : Finset (ListBlockIndex paths L × Fin n)}
    (simple : ∀ i, (paths i).Nodup) {a b : ListBlockIndex paths L × Fin n}
    (edge : SupportedWidthConflict paths D L B support a b)
    (left : a∈support) (right : b∈support) :
    ∃ q ⊆ support, q.card=4 ∧ a∈q ∧ b∈q ∧ SupportedWidthConflict paths D L B q a b := by
  let pack (c d : ListBlockIndex paths L × Fin n) := ({a,b,c,d} : Finset _)
  have subset {c d} (hc : c∈support) (hd : d∈support) : pack c d ⊆ support := by
    simp [pack,insert_subset_iff,left,right,hc,hd]
  rcases edge with path | degree
  · rcases path with ⟨same,order,x,⟨i,diff,parent,on,corner,forward,backward,cOn,dOn⟩ |
      ⟨j,diff,parent,on,corner,forward,backward,cOn,dOn⟩⟩
    · let q := pack (i,x) (b.1,x)
      have card : q.card=4 :=
        widthReturnCells_card Sigma.fst order.ne parent rfl same rfl (listBefore_ne forward).symm
      refine ⟨q,subset cOn dOn,card,by simp [q,pack],by simp [q,pack],Or.inl ?_⟩
      exact ⟨same,order,x,Or.inl ⟨i,diff,parent,on,corner,forward,backward,by simp [q,pack],by simp [q,pack]⟩⟩
    · let q := pack (a.1,x) (j,x)
      have card : q.card=4 :=
        widthReturnCells_card Sigma.fst order.ne rfl parent same rfl (listBefore_ne forward).symm
      refine ⟨q,subset cOn dOn,card,by simp [q,pack],by simp [q,pack],Or.inl ?_⟩
      exact ⟨same,order,x,Or.inr ⟨j,diff,parent,on,corner,forward,backward,by simp [q,pack],by simp [q,pack]⟩⟩
  · let raw (i : B) := splitListPaths paths L i.val
    obtain ⟨i,j,v,w,x,rfl,rfl,arrival,same,diff,forward,backward,cOn,dOn⟩ := degree
    have simpleRow : (raw i).Nodup := List.filter_sublist.nodup (simple i.val.fst)
    have distinct : v.fst≠x.fst := (listBefore_ne (splitListVertices_step simpleRow forward)).symm
    let q := ({(i.val,v.fst),(j.val,w.fst),(i.val,x.fst),(j.val,x.fst)} : Finset _)
    have included : q ⊆ support := by simp [q,insert_subset_iff,left,right,cOn,dOn]
    refine ⟨q,included,widthReturnCells_card Sigma.fst arrival.ne rfl rfl same rfl distinct,
      by simp [q],by simp [q],Or.inr ?_⟩
    exact ⟨i,j,v,w,x,rfl,rfl,arrival,same,diff,forward,backward,by simp [q],by simp [q]⟩

/-- The four-incidence return sets entirely inside the selected support. -/
noncomputable def supportedWidthReturnSets {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support : Finset (ListBlockIndex paths L × Fin n)) :
    Finset (Finset (ListBlockIndex paths L × Fin n)) := by
  classical
  exact (support.powersetCard 4).filter (fun q =>
    ∃ a∈q, ∃ b∈q, SupportedWidthConflict paths D L B q a b)

theorem fittedWidthSupport_subset_occupied {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)}
    {A : Finset (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D)} :
    fittedWidthSupport paths D L B A ⊆ pieceIncidences (splitListPaths paths L) univ := by
  classical
  let raw (i : B) := splitListPaths paths L i.val
  intro x on
  obtain ⟨⟨i,v⟩,member,rfl⟩ := mem_image.mp on
  have present : v∈splitListVertices raw D i := (mem_pieceIncidences.mp (mem_filter.mp member).1).2
  refine mem_pieceIncidences.mpr ⟨mem_univ _,?_⟩
  change v.fst∈raw i
  rw [← splitListVertices_project raw D i]
  exact List.mem_map_of_mem present

/-- Deleting a hitting set for the four-cell constraints preserves
half-five exclusion on the fitted pieces and fixed vertex copies. -/
theorem frozenFittedWidths_halfFive_of_return_hitting {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ) (B : Finset (ListBlockIndex paths L))
    (support deleted : Finset (ListBlockIndex paths L × Fin n))
    (within : deleted⊆pieceIncidences (splitListPaths paths L) univ)
    (hits : ∀ q∈supportedWidthReturnSets paths D L B support, (q∩deleted).Nonempty) :
    let outside := pieceIncidences (splitListPaths paths L) univ \ support
    HalfBridgeFree (Before (frozenFittedWidthRows paths D L B (deleted ∪ outside))) 5 := by
  classical
  let cells := pieceIncidences (splitListPaths paths L) univ
  let retained := support \ deleted
  have outside : cells \ retained = deleted ∪ (cells \ support) := by
    ext a
    simp only [mem_sdiff,mem_union,retained,not_and,not_not]
    grind
  have safe := frozenFittedWidths_halfFive_of_supported_cover paths simple free D L B retained ∅ ?_
  · change HalfBridgeFree (Before (frozenFittedWidthRows paths D L B (∅ ∪ (cells \ retained)))) 5 at safe
    simpa only [empty_union,outside] using safe
  · dsimp only
    intro a b edge
    rw [empty_union]
    have bounds := (edge.to_crossing simple).endpoints
    have occupiedA : a∈cells := mem_pieceIncidences.mpr ⟨mem_univ _,bounds.2.1⟩
    have occupiedB : b∈cells := mem_pieceIncidences.mpr ⟨mem_univ _,bounds.2.2⟩
    by_contra missing
    push Not at missing
    have left : a∈retained := by by_contra h; exact missing.1 (mem_sdiff.mpr ⟨occupiedA,h⟩)
    have right : b∈retained := by by_contra h; exact missing.2 (mem_sdiff.mpr ⟨occupiedB,h⟩)
    obtain ⟨q,sub,four,onA,onB,atQ⟩ := edge.exists_return_cells simple left right
    have inFamily : q∈supportedWidthReturnSets paths D L B support :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans sdiff_subset,four⟩,a,onA,b,onB,atQ⟩
    obtain ⟨x,hit⟩ := hits q inFamily
    exact (mem_sdiff.mp (sub (mem_inter.mp hit).1)).2 (mem_inter.mp hit).2

private theorem supportedWidthConflict_mono {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} {small large : Finset (ListBlockIndex paths L × Fin n)}
    {a b : ListBlockIndex paths L × Fin n} (sub : small⊆large)
    (edge : SupportedWidthConflict paths D L B small a b) :
    SupportedWidthConflict paths D L B large a b := by
  rcases edge with path | degree
  · rcases path with ⟨same,order,x,⟨i,diff,parent,on,corner,forward,backward,cOn,dOn⟩ |
      ⟨j,diff,parent,on,corner,forward,backward,cOn,dOn⟩⟩
    · exact Or.inl ⟨same,order,x,Or.inl ⟨i,diff,parent,on,corner,forward,backward,sub cOn,sub dOn⟩⟩
    · exact Or.inl ⟨same,order,x,Or.inr ⟨j,diff,parent,on,corner,forward,backward,sub cOn,sub dOn⟩⟩
  · obtain ⟨i,j,v,w,x,eqA,eqB,arrival,same,diff,forward,backward,cOn,dOn⟩ := degree
    exact Or.inr ⟨i,j,v,w,x,eqA,eqB,arrival,same,diff,forward,backward,sub cOn,sub dOn⟩

/-- A cover using the two corners also hits the four-cell constraints. -/
theorem supportedWidthReturnSets_hit_of_corner_cover {n p D L : ℕ}
    {paths : Fin p → List (Fin n)} {B : Finset (ListBlockIndex paths L)}
    {support mask : Finset (ListBlockIndex paths L × Fin n)}
    (cover : ∀ ⦃a b⦄, a∈support → b∈support →
      SupportedWidthConflict paths D L B support a b → a∈mask ∨ b∈mask) :
    ∀ q∈supportedWidthReturnSets paths D L B support, (q∩mask).Nonempty := by
  classical
  intro q member
  obtain ⟨size, a, aOn, b, bOn, edge⟩ := mem_filter.mp member
  have sub := (mem_powersetCard.mp size).1
  rcases cover (sub aOn) (sub bOn) (supportedWidthConflict_mono sub edge) with hit | hit
  · exact ⟨a,mem_inter.mpr ⟨aOn,hit⟩⟩
  · exact ⟨b,mem_inter.mpr ⟨bOn,hit⟩⟩

/-- A minimum hitting set has both four-point bounds, and a corner cover
certified by the supported graph matching cannot be cheaper. -/
theorem exists_minimum_supported_width_return_hitting {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ) (B : Finset (ListBlockIndex paths L))
    (support : Finset (ListBlockIndex paths L × Fin n)) :
    let family := supportedWidthReturnSets paths D L B support
    ∃ deleted ⊆ support, (∀ q∈family, (q∩deleted).Nonempty) ∧
      (∀ other ⊆ support, (∀ q∈family, (q∩other).Nonempty) → deleted.card≤other.card) ∧
      6*deleted.card≤2*family.card+support.card ∧ 15*deleted.card≤4*family.card+3*support.card ∧
      ∃ matching, CutMatching (SupportedWidthConflict paths D L B support) support matching ∧
        deleted.card≤matching.card := by
  classical
  let family := supportedWidthReturnSets paths D L B support
  have bound {q} (on : q∈family) : q⊆support ∧ q.card=4 :=
    mem_powersetCard.mp ((mem_filter.mp on).1)
  obtain ⟨picked,inside,hits,six,fifteen⟩ := four_point_hitting_set_card_paired support family
    (fun _ on => (bound on).1) (fun _ on => (bound on).2)
  let admissible (size : ℕ) := ∃ mask ⊆ support, (∀ q∈family, (q∩mask).Nonempty) ∧ mask.card=size
  have existsSize : ∃ size, admissible size := ⟨picked.card,picked,inside,hits,rfl⟩
  obtain ⟨deleted,contained,safe,size⟩ := Nat.find_spec existsSize
  have minimum {other : Finset (ListBlockIndex paths L × Fin n)}
      (otherIn : other⊆support) (otherHits : ∀ q∈family, (q∩other).Nonempty) :
      deleted.card≤other.card := size.symm ▸ Nat.find_min' existsSize ⟨other,otherIn,otherHits,rfl⟩
  have smaller := minimum inside hits
  obtain ⟨corner,cornerIn,matching,card,matched,cover,_⟩ :=
    fittedWidth_subrelation_cover_and_matching paths simple free D L B support
      (SupportedWidthConflict paths D L B support) (fun {_ _} e => e.to_crossing simple)
  have hitsCorner : ∀ q∈family, (q∩corner).Nonempty :=
    supportedWidthReturnSets_hit_of_corner_cover (by
      intro a b ha hb edge
      have selected {x : ListBlockIndex paths L × Fin n} (on : x∈support)
          (either : x∈corner ∪ (pieceIncidences (splitListPaths paths L) univ \ support)) :
          x∈corner :=
        (mem_union.mp either).elim id (fun out => ((mem_sdiff.mp out).2 on).elim)
      exact (cover edge).imp (selected ha) (selected hb))
  exact ⟨deleted,contained,safe,fun _ x h => minimum x h,
    (Nat.mul_le_mul_left 6 smaller).trans six,(Nat.mul_le_mul_left 15 smaller).trans fifteen,
    matching,matched,(minimum cornerIn hitsCorner).trans_eq card⟩

/-- Compare retained mass with either generic four-point bound and pay
peeling on the actual fitted supports. -/
def WidthReturnHittingCertificate {n p : ℕ} (paths : Fin p → List (Fin n))
    (retention : ℕ) : Prop :=
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  ∃ (B : Finset (ListBlockIndex paths L))
    (A : Finset (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D)),
    let support := fittedWidthSupport paths D L B A
    let K : ℝ := support.card
    let E : ℝ := (supportedWidthReturnSets paths D L B support).card
    B.card≤p ∧ A.card≤n ∧
    (M:ℝ)/retention + (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card ≤
      max ((5*K-2*E)/6) ((12*K-4*E)/15)

/-- Either four-point deletion bound gives an original-average half-five
witness when the retained mass covers the actual support charges. -/
theorem regularization_list_frozen_half_five_of_width_return_hitting {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) (positive : 0<retention)
    (certificate : WidthReturnHittingCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨B,A,pathsFit,verticesFit,charge⟩ := certificate
  let support := fittedWidthSupport paths D L B A
  let family := supportedWidthReturnSets paths D L B support
  obtain ⟨deleted,inside,hits,_,six,fifteen,_,_,_⟩ :=
    exists_minimum_supported_width_return_hitting paths simple free D L B support
  refine regularization_list_frozen_half_five_of_fitted_width_mask paths simple hn hp dense long positive
    ⟨B,A,deleted,pathsFit,verticesFit,inside,?_,?_⟩
  · exact frozenFittedWidths_halfFive_of_return_hitting paths simple free D L B support deleted
      (inside.trans fittedWidthSupport_subset_occupied) hits
  · change (M:ℝ)/retention ≤ (support.card:ℝ)-deleted.card
      -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*B.card
    have sixReal : 6*(deleted.card:ℝ) ≤ 2*(family.card:ℝ)+support.card := by exact_mod_cast six
    have fifteenReal : 15*(deleted.card:ℝ) ≤ 4*(family.card:ℝ)+3*(support.card:ℝ) := by exact_mod_cast fifteen
    have compare : max ((5*(support.card:ℝ)-2*(family.card:ℝ))/6)
        ((12*(support.card:ℝ)-4*(family.card:ℝ))/15) ≤ (support.card:ℝ)-deleted.card :=
      max_le (by linarith only [sixReal]) (by linarith only [fifteenReal])
    have sufficient := charge.trans compare
    linarith

/-- The four-incidence hitting certificate also yields a distinct
nonempty witness from distinct nonempty simple input. -/
theorem regularization_literal_frozen_half_five_of_width_return_hitting {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (large : 8≤retention)
    (certificate : WidthReturnHittingCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense large
      (fun long => regularization_list_frozen_half_five_of_width_return_hitting
        paths (fun i => (valid i).2) free hn hp dense long (by omega) certificate)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
