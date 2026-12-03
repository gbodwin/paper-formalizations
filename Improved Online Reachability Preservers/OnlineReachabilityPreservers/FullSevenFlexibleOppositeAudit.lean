import OnlineReachabilityPreservers.FullSevenSequentialRepair
import OnlineReachabilityPreservers.RainbowListSearch

/-! A single early incidence can pay for several opposite comparisons
and erase the common end extension of a two-step return. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex
set_option maxRecDepth 8192

local notation "Before" => BeforeIn
local instance decidableFlexibleBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

def flexibleOppositeAuditRows : Fin 4 → List (Fin 13) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11],[9,8,5],[10,12],[12,4]]

abbrev FlexibleOppositeAuditIndex := ListBlockIndex flexibleOppositeAuditRows 6
abbrev flexibleOppositeAuditPieces := splitListPaths flexibleOppositeAuditRows 6
private abbrev J := FlexibleOppositeAuditIndex

def flexibleOppositeAuditEarly : J := ⟨0,⟨0,by decide⟩⟩
def flexibleOppositeAuditLate : J := ⟨0,⟨1,by decide⟩⟩
def flexibleOppositeAuditReverse : J := ⟨1,⟨0,by decide⟩⟩
def flexibleOppositeAuditFirst : J := ⟨2,⟨0,by decide⟩⟩
def flexibleOppositeAuditLast : J := ⟨3,⟨0,by decide⟩⟩

private abbrev rows := flexibleOppositeAuditRows
private abbrev pieces := flexibleOppositeAuditPieces
private abbrev early := flexibleOppositeAuditEarly
private abbrev late := flexibleOppositeAuditLate
private abbrev reverse := flexibleOppositeAuditReverse
private abbrev leg₁ := flexibleOppositeAuditFirst
private abbrev leg₂ := flexibleOppositeAuditLast

def flexibleOppositeAuditMask : Finset (J × Fin 13) := {(early,5)}
private abbrev mask := flexibleOppositeAuditMask
private noncomputable abbrev kept := erasePieceIncidences pieces mask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem originalSearch : ∀ (fuel row : Fin 4) (x y : Fin 13), Before rows row x y →
    rainbowSearch rows fuel.val ((List.finRange 4).filter fun i => decide (i ≠ row)) x y = false := by
  decide +kernel

theorem flexibleOppositeAuditRows_fullFree (cutoff : ℕ) : BridgeFree (Before rows) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch rows originalSearch d

/-- The opposite comparison 8→5 becomes the river of a size-five
bridge after the prescribed width-six split. -/
theorem flexibleOppositeAudit_split_has_fullFive : Nonempty (Bridge (Before pieces) 3) := by
  let vertices : Fin 5 → Fin 13 := ![8,10,12,4,5]
  let arcs : Fin 4 → J := ![late,leg₁,leg₂,early]
  have vd : Function.Injective vertices := by decide
  have ad : Function.Injective arcs := by decide
  have rd : ∀ i, reverse ≠ arcs i := by decide
  have steps : ∀ i, Before pieces (arcs i) (vertices i.castSucc) (vertices i.succ) := by decide
  exact ⟨⟨vertices,arcs,reverse,vd,ad,rd,by decide,steps⟩⟩

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 3000 in
private theorem oppositeEnd (i j q : J) (x y : Fin 13) :
    i ≠ j → i.fst = j.fst → i.fst ≠ q.fst → x ∈ pieces i → y ∈ pieces j →
    Before rows i.fst y x → Before pieces q x y → j = early ∧ y = 5 := by
  have shape : ∀ (i j : J) (x y : Fin 13), i ≠ j → i.fst = j.fst →
      x ∈ pieces i → y ∈ pieces j → Before rows i.fst y x → i = late ∧ j = early := by
    decide +kernel
  have endAtFive : ∀ (q : J) (x y : Fin 13), q.fst ≠ 0 →
      x ∈ pieces late → y ∈ pieces early → Before pieces q x y → y = 5 := by
    decide +kernel
  intro apart same other onX onY back inward
  obtain ⟨rfl,rfl⟩ := shape i j x y apart same onX onY back
  exact ⟨rfl,endAtFive q x y other.symm onX onY inward⟩

private theorem flexibleOppositeAudit_cover : CrossedOppositeIncidenceCover rows pieces Sigma.fst mask := by
  intro i j q x y apart same other left right back inward
  obtain ⟨rfl,rfl⟩ := oppositeEnd i j q x y apart same other left right back inward
  exact Or.inr (Or.inr (Or.inl (mem_singleton_self _)))

/-- Two disjoint late-end constraints force at least two deletions under
the same-vertex rule. -/
theorem flexibleOppositeAudit_same_vertex_cost (deleted : Finset (J × Fin 13))
    (covers : ∀ ⦃a b⦄, CrossedOppositeConflict rows pieces Sigma.fst a b →
      a ∈ deleted ∨ b ∈ deleted) : 2 ≤ (pieceIncidences pieces univ ∩ deleted).card := by
  have edge₈ : CrossedOppositeConflict rows pieces Sigma.fst (late,8) (reverse,8) :=
    ⟨rfl,early,5,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have edge₉ : CrossedOppositeConflict rows pieces Sigma.fst (late,9) (reverse,9) :=
    ⟨rfl,early,5,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  let occupied := pieceIncidences pieces univ ∩ deleted
  have live {a : J × Fin 13} (on : a.2 ∈ pieces a.1) (marked : a ∈ deleted) : a ∈ occupied :=
    mem_inter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,on⟩,marked⟩
  obtain ⟨a,onA,rankA⟩ : ∃ a ∈ occupied, (a : J × Fin 13).2 = 8 :=
    (covers edge₈).elim (fun h => ⟨_,live edge₈.source_mem h,rfl⟩)
      (fun h => ⟨_,live edge₈.target_mem h,rfl⟩)
  obtain ⟨b,onB,rankB⟩ : ∃ b ∈ occupied, (b : J × Fin 13).2 = 9 :=
    (covers edge₉).elim (fun h => ⟨_,live edge₉.source_mem h,rfl⟩)
      (fun h => ⟨_,live edge₉.target_mem h,rfl⟩)
  exact one_lt_card.mpr ⟨a,onA,b,onB,fun eq => (by decide : (8 : Fin 13) ≠ 9)
    (rankA.symm.trans ((congrArg Prod.snd eq).trans rankB))⟩

private theorem simplePieces (j : J) : (pieces j).Nodup := by revert j; decide

private theorem keptSteps {i x y} (h : Before kept i x y) : Before pieces i x y :=
  listBefore_of_sublist (simplePieces i) (erasePieceIncidences_sublist _ _ _) h

set_option maxHeartbeats 4000000 in
private theorem extensionEnd (i j a c : J) (x y z w : Fin 13)
    (apart : i ≠ j) (same : i.fst = j.fst) (aOther : i.fst ≠ a.fst) (cOther : i.fst ≠ c.fst)
    (onX : x ∈ pieces i) (right : Before pieces j y w)
    (first : Before pieces a x z) (last : Before pieces c z y) :
    j = early ∧ w = 5 := by
  have main : ∀ (i j : J), i ≠ j → i.fst = j.fst → i.fst = 0 := by decide
  have leftCases : ∀ (a : J) (x z : Fin 13), a.fst ≠ 0 →
      x ∈ rows 0 → Before pieces a x z → z = 8 ∨ z = 5 ∨ z = 12 := by decide
  have endCase : ∀ (c : J) (z y : Fin 13), c.fst ≠ 0 →
    (z = 8 ∨ z = 5 ∨ z = 12) → Before pieces c z y → y = 5 ∨ y = 4 := by decide
  have rightCase : ∀ (j : J) (y w : Fin 13), j.fst = 0 →
    (y = 5 ∨ y = 4) → Before pieces j y w → j = early ∧ w = 5 := by decide
  have onMain := main i j apart same
  exact rightCase j y w (same.symm.trans onMain)
    (endCase c z y (onMain ▸ cOther.symm)
      (leftCases a x z (onMain ▸ aOther.symm)
        (onMain ▸ (mem_localPathBlock.mp onX).1) first) last) right

private theorem flexibleOppositeAudit_residual :
    extendibleCrossingPairs rows kept Sigma.fst = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ h
  simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at h
  obtain ⟨apart,same,_,⟨u,left⟩,⟨w,right⟩,a,c,z,aOther,cOther,_,first,last⟩ := h
  obtain ⟨rfl,rfl⟩ := extensionEnd i j a c x y z w apart same aOther cOther
     (keptSteps left).2.1 (keptSteps right) (keptSteps first) (keptSteps last)
  exact (mem_erasePieceIncidences.mp right.2.1).2 (mem_singleton_self _)

/-- The one early deletion both removes the opposite comparisons and
leaves no extendible crossed return. The split then excludes full bridges
through seven. -/
theorem flexibleOppositeAudit_early_repair :
    (pieceIncidences pieces univ ∩ mask).card = 1 ∧
    groupedExtensionCharge rows kept Sigma.fst Sigma.fst = 0 ∧
    BridgeFree (Before kept) 7 := by
  have pathsSimple : ∀ i, (rows i).Nodup := by decide
  have opposite := (noCrossedParentReturnUpTo_one_iff_incidence_cover simplePieces mask).mpr
    flexibleOppositeAudit_cover
  have cover : CrossedTwoStepExtensionCover rows kept Sigma.fst ∅ ∅ := by
    intro i j a c x y z apart same aOther cOther distinct _ _ back first last left right
    have e : ((i,x),(j,y)) ∈ extendibleCrossingPairs rows kept Sigma.fst := by
      simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and]
      exact ⟨apart,same,back,left,right,a,c,z,aOther,cOther,distinct,first,last⟩
    rw [flexibleOppositeAudit_residual] at e
    exact (notMem_empty _ e).elim
  have keptSimple (j : J) : (kept j).Nodup :=
    (erasePieceIncidences_sublist _ _ _).nodup (simplePieces j)
  have proj {i x y} (step : Before kept i x y) : Before rows i.fst x y :=
    splitPath_step pathsSimple (keptSteps step)
  have parentDisjoint {i j x} (apart : i ≠ j) (same : Sigma.fst i = Sigma.fst j)
      (first : x ∈ kept i) (last : x ∈ kept j) : False :=
    splitListPaths_disjoint apart same (mem_erasePieceIncidences.mp first).1
      (mem_erasePieceIncidences.mp last).1
  have separate {i j : J} (apart : i ≠ j) (same : i.fst = j.fst) :
      (∀ ⦃x y⦄, x ∈ kept i → y ∈ kept j → Before rows i.fst x y) ∨
      (∀ ⦃x y⦄, x ∈ kept i → y ∈ kept j → Before rows i.fst y x) :=
    (listBlocks_ordered rows 6 apart same).imp
      (fun h {_ _} left right => h (mem_erasePieceIncidences.mp left).1
        (mem_erasePieceIncidences.mp right).1)
      (fun h {_ _} left right => h (mem_erasePieceIncidences.mp right).1
        (mem_erasePieceIncidences.mp left).1)
  have safe := fullSevenReturnErasureSafe_of_extension_cover Sigma.fst keptSimple
    (fun {_ _ _} => proj) opposite (fun {_ _} => separate) ∅ ∅ cover
  have repaired := fullBridgeFree_after_seven_return_erasure Sigma.fst keptSimple
    (fun {_ _ _} => proj) (fun {_ _ _} => parentDisjoint) (flexibleOppositeAuditRows_fullFree 7) _ safe
  have erasedEmpty : erasePieceIncidences kept (crossedExtensionDeletions kept ∅ ∅) = kept := by
    simp [crossedExtensionDeletions]
    funext j
    simp [erasePieceIncidences]
  have fixed : BridgeFree (Before kept) 7 := erasedEmpty ▸ repaired
  refine ⟨?_,?_,fixed⟩
  · have present : (early,5) ∈ pieceIncidences pieces univ :=
      mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
    change (pieceIncidences pieces univ ∩ {(early,5)}).card = 1
    rw [inter_singleton_of_mem present,card_singleton]
  · simp [groupedExtensionCharge,flexibleOppositeAudit_residual,extensionPrefixLength,extensionSuffixLength]

/-- The early deletion disrupts the extension while leaving the bare
return from 10 to 4 through 12. -/
theorem flexibleOppositeAudit_retains_bare_return : ¬ NoCrossedTwoStepReturn rows kept Sigma.fst := by
  intro noReturn
  have live {i x} (old : x ∈ pieces i) (outside : (i,x) ∉ mask) : x ∈ kept i :=
    mem_erasePieceIncidences.mpr ⟨old,outside⟩
  have lift {i x y} (old : Before pieces i x y)
      (lx : (i,x) ∉ mask) (ly : (i,y) ∉ mask) : Before kept i x y :=
    (listBefore_sublist_iff (simplePieces i) (erasePieceIncidences_sublist _ _ _)
      (live old.1 lx) (live old.2.1 ly)).mpr old
  exact noReturn (i := late) (j := early) (a := leg₁) (c := leg₂)
    (x := 10) (y := 4) (z := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (live (by decide) (by decide)) (live (by decide) (by decide)) (by decide)
    (lift (by decide) (by decide) (by decide)) (lift (by decide) (by decide) (by decide))

end OnlineReachabilityPreservers.SourceAudit
