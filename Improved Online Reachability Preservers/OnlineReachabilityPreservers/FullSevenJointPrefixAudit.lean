import OnlineReachabilityPreservers.FullSevenExtensionPrefixBudget
import OnlineReachabilityPreservers.RainbowListSearch

/-! One prescribed-width trim removes an opposite comparison and the
extension of a two-step return on the same pair of blocks. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

local notation "Before" => BeforeIn
local instance decidableJointBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

def jointPrefixAuditRows : Fin 4 → List (Fin 13) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11],[6,5],[8,12],[12,4]]

abbrev JointPrefixAuditIndex := ListBlockIndex jointPrefixAuditRows 6

abbrev jointPrefixAuditPieces := splitListPaths jointPrefixAuditRows 6

def jointPrefixAuditEarly : JointPrefixAuditIndex := ⟨0,⟨0,by decide⟩⟩
def jointPrefixAuditLate : JointPrefixAuditIndex := ⟨0,⟨1,by decide⟩⟩
def jointPrefixAuditOpposite : JointPrefixAuditIndex := ⟨1,⟨0,by decide⟩⟩
def jointPrefixAuditDetourFirst : JointPrefixAuditIndex := ⟨2,⟨0,by decide⟩⟩
def jointPrefixAuditDetourLast : JointPrefixAuditIndex := ⟨3,⟨0,by decide⟩⟩

def jointPrefixAuditDeleted := contiguousLaterPrefixDeletions jointPrefixAuditRows 6 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem jointPrefixAudit_search : ∀ (fuel row : Fin 4) (x y : Fin 13),
    Before jointPrefixAuditRows row x y →
    rainbowSearch jointPrefixAuditRows fuel.val ((List.finRange 4).filter fun i => decide (i ≠ row)) x y = false := by
  decide +kernel

theorem jointPrefixAuditRows_fullFree (cutoff : ℕ) : BridgeFree (Before jointPrefixAuditRows) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch jointPrefixAuditRows jointPrefixAudit_search d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 3000 in
private theorem jointPrefixAudit_opposite_span :
    CrossedOneStepReturnOriginalSpanLE jointPrefixAuditRows jointPrefixAuditPieces Sigma.fst 2 := by
  unfold CrossedOneStepReturnOriginalSpanLE
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 3000 in
private theorem jointPrefixAudit_two_step_span :
    ∀ e ∈ extendibleCrossingPairs jointPrefixAuditRows jointPrefixAuditPieces Sigma.fst,
      (jointPrefixAuditRows e.1.1.fst).idxOf e.1.2 - (jointPrefixAuditRows e.1.1.fst).idxOf e.2.2 ≤ 2+2 := by
  have onMain : ∀ (i j : JointPrefixAuditIndex), i ≠ j → i.fst = j.fst → i.fst = 0 := by decide
  have beginDetour : ∀ (i a : JointPrefixAuditIndex) (x z : Fin 13),
      i.fst = 0 → a.fst ≠ 0 → x ∈ jointPrefixAuditPieces i → Before jointPrefixAuditPieces a x z →
      (x = 6 ∧ z = 5) ∨ (x = 8 ∧ z = 12) := by decide
  have noDetour : ∀ (c : JointPrefixAuditIndex) (y : Fin 13), c.fst ≠ 0 →
      ¬ Before jointPrefixAuditPieces c 5 y := by decide
  have returnEnd : ∀ (c : JointPrefixAuditIndex) (y : Fin 13), c.fst ≠ 0 →
      Before jointPrefixAuditPieces c 12 y → y = 4 := by decide
  rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ he
  simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at he
  obtain ⟨apart,same,_,⟨u,first⟩,_,a,c,z,aOther,cOther,_,inward,outward⟩ := he
  have atMain := onMain i j apart same
  have awayA : a.fst ≠ 0 := atMain ▸ aOther.symm
  have awayC : c.fst ≠ 0 := atMain ▸ cOther.symm
  rcases beginDetour i a x z atMain awayA first.2.1 inward with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (noDetour c y awayC outward).elim
  · obtain rfl : y = 4 := returnEnd c y awayC outward
    change (jointPrefixAuditRows i.fst).idxOf 8 - (jointPrefixAuditRows i.fst).idxOf 4 ≤ 2+2
    rw [atMain]
    decide

/-- Both crossings exist across the same cut before the shared trim. -/
theorem jointPrefixAudit_crossings :
    ¬ NoCrossedParentReturnUpTo jointPrefixAuditRows jointPrefixAuditPieces Sigma.fst 1 ∧
      ¬ NoExtendedCrossedTwoStepReturn jointPrefixAuditRows jointPrefixAuditPieces Sigma.fst := by
  constructor
  · intro none
    exact none (i := jointPrefixAuditLate) (j := jointPrefixAuditEarly) (d := 1)
      (by decide) (by decide) le_rfl ![6,5] ![jointPrefixAuditOpposite]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro none
    exact none (i := jointPrefixAuditLate) (j := jointPrefixAuditEarly)
      (a := jointPrefixAuditDetourFirst) (c := jointPrefixAuditDetourLast)
      (u := 7) (x := 8) (z := 12) (y := 4) (w := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The split creates a size-five bridge with the opposite step as river. -/
theorem jointPrefixAudit_split_has_fullFive :
    Nonempty (Bridge (Before jointPrefixAuditPieces) 3) := by
  let vertices : Fin 5 → Fin 13 := ![6,8,12,4,5]
  let arcs : Fin 4 → JointPrefixAuditIndex :=
    ![jointPrefixAuditLate,jointPrefixAuditDetourFirst,jointPrefixAuditDetourLast,jointPrefixAuditEarly]
  have verticesDistinct : Function.Injective vertices := by decide
  have arcsDistinct : Function.Injective arcs := by decide
  have riverDifferent : ∀ i, jointPrefixAuditOpposite ≠ arcs i := by decide
  have steps : ∀ i, Before jointPrefixAuditPieces (arcs i) (vertices i.castSucc) (vertices i.succ) := by decide
  exact ⟨⟨vertices,arcs,jointPrefixAuditOpposite,verticesDistinct,arcsDistinct,riverDifferent,by decide,steps⟩⟩

/-- The same trim erases the opposite start 6 and the predecessors of
the two-step start 8. The two-step start itself survives. -/
theorem jointPrefixAudit_repaired :
    jointPrefixAuditDeleted = {(jointPrefixAuditLate,6),(jointPrefixAuditLate,7)} ∧
      BridgeFree (Before (erasePieceIncidences jointPrefixAuditPieces jointPrefixAuditDeleted)) 7 ∧
      ¬ NoCrossedTwoStepReturn jointPrefixAuditRows
        (erasePieceIncidences jointPrefixAuditPieces jointPrefixAuditDeleted) Sigma.fst := by
  have simple : ∀ i, (jointPrefixAuditRows i).Nodup := by decide
  have pieceSimple (i : JointPrefixAuditIndex) : (jointPrefixAuditPieces i).Nodup :=
    List.filter_sublist.nodup (simple i.fst)
  refine ⟨by decide,?_,?_⟩
  · have safe := fullSevenReturnErasureSafe_of_contiguous_joint_spans jointPrefixAuditRows simple
      (by decide) jointPrefixAudit_opposite_span jointPrefixAudit_two_step_span
    exact fullBridgeFree_after_seven_return_erasure (fun i : JointPrefixAuditIndex => i.fst) pieceSimple
      (fun {i _ _} step => listBefore_of_sublist (paths := fun j : JointPrefixAuditIndex => jointPrefixAuditRows j.fst)
        (simple i.fst) List.filter_sublist step)
      (fun {_ _ _} => splitListPaths_disjoint) (jointPrefixAuditRows_fullFree 7) jointPrefixAuditDeleted safe
  · intro noReturn
    have keep {i x} (on : x ∈ jointPrefixAuditPieces i) (ok : (i,x) ∉ jointPrefixAuditDeleted) :
        x ∈ erasePieceIncidences jointPrefixAuditPieces jointPrefixAuditDeleted i :=
      mem_erasePieceIncidences.mpr ⟨on,ok⟩
    have keepStep {i x y} (step : Before jointPrefixAuditPieces i x y)
        (left : (i,x) ∉ jointPrefixAuditDeleted) (right : (i,y) ∉ jointPrefixAuditDeleted) :
        Before (erasePieceIncidences jointPrefixAuditPieces jointPrefixAuditDeleted) i x y :=
      (listBefore_sublist_iff (pieceSimple i) (erasePieceIncidences_sublist _ _ _)
        (keep step.1 left) (keep step.2.1 right)).mpr step
    exact noReturn (i := jointPrefixAuditLate) (j := jointPrefixAuditEarly)
      (a := jointPrefixAuditDetourFirst) (c := jointPrefixAuditDetourLast) (x := 8) (y := 4) (z := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (keep (by decide) (by decide)) (keep (by decide) (by decide)) (by decide)
      (keepStep (by decide) (by decide) (by decide)) (keepStep (by decide) (by decide) (by decide))

end OnlineReachabilityPreservers.SourceAudit
