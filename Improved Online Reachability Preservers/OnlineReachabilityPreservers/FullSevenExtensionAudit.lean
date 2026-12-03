import OnlineReachabilityPreservers.RainbowListSearch
import OnlineReachabilityPreservers.FullSevenExtensionErasure

/-! Finite separation of crossed-return erasure from extension erasure. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

local notation "Before" => BeforeIn
local instance decidableFixtureBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

/-- Two private two-step detours return to earlier vertices of the long row. -/
def extensionAuditParents : Fin 5 → List (Fin 8) :=
  ![[0,1,2,3,4,5],[4,6],[6,0],[5,7],[7,2]]
def extensionAuditPieces : Fin 6 → List (Fin 8) :=
  ![[0,1,2],[3,4,5],[4,6],[6,0],[5,7],[7,2]]
def extensionAuditParent : Fin 6 → Fin 5 := ![0,0,1,2,3,4]
private def extensionAuditStarts : Finset (Fin 6 × Fin 8) := {(1,4)}
def extensionAuditDeleted : Finset (Fin 6 × Fin 8) :=
  crossedExtensionDeletions extensionAuditPieces extensionAuditStarts ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem extensionAuditParents_search : ∀ (fuel row : Fin 5) (x y : Fin 8),
    Before extensionAuditParents row x y →
    rainbowSearch extensionAuditParents fuel.val ((List.finRange 5).filter fun i => decide (i ≠ row)) x y = false := by
  decide +kernel

theorem extensionAuditParents_fullFree (cutoff : ℕ) : BridgeFree (Before extensionAuditParents) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch extensionAuditParents extensionAuditParents_search d

private theorem oneStepSafe_of_table {I J V : Type*} [DecidableEq V]
    {parents : I → List V} {pieces : J → List V} {parent : J → I}
    (tested : ∀ i j q x y, i ≠ j → parent i = parent j → parent i ≠ parent q →
      x ∈ pieces i → y ∈ pieces j → Before parents (parent i) y x → ¬ Before pieces q x y) :
    NoCrossedParentReturnUpTo parents pieces parent 1 := by
  intro i j d apart same small v a other _ left right reverse along
  have size : d = 0 ∨ d = 1 := by omega
  rcases size with rfl | rfl
  · exact listBefore_ne reverse (congrArg v (Fin.ext rfl))
  exact tested i j (a 0) (v 0) (v 1) apart same (other 0) left right reverse (along 0)

private theorem separated_of_indexed_order {I J V : Type*} [DecidableEq V] [LinearOrder J]
    {parents : I → List V} {pieces : J → List V} {parent : J → I}
    (order : ∀ i j x y, i < j → parent i = parent j →
      x ∈ pieces i → y ∈ pieces j → Before parents (parent i) x y)
    {i j : J} (apart : i ≠ j) (same : parent i = parent j) :
    (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before parents (parent i) x y) ∨
    (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before parents (parent i) y x) := by
  rcases lt_or_gt_of_ne apart with forward | reverse
  · exact Or.inl fun {x y} => order i j x y forward same
  · exact Or.inr fun {x y} mx my => same.symm ▸ order j i y x reverse same.symm my mx

private theorem extensionAuditCover :
    CrossedTwoStepExtensionCover extensionAuditParents extensionAuditPieces extensionAuditParent
      extensionAuditStarts ∅ := by
  intro i j a c x y z apart same aOther cOther distinct left right back first last extendLeft extendRight
  have cross : ∀ (i j : Fin 6) (x y : Fin 8), i ≠ j →
      extensionAuditParent i = extensionAuditParent j →
      x ∈ extensionAuditPieces i → y ∈ extensionAuditPieces j →
      Before extensionAuditParents (extensionAuditParent i) y x → i = 1 ∧ j = 0 := by decide
  obtain ⟨rfl,rfl⟩ := cross i j x y apart same left right back
  have targets : ∀ (a : Fin 6) (x z : Fin 8), extensionAuditParent 1 ≠ extensionAuditParent a →
      x ∈ extensionAuditPieces 1 → Before extensionAuditPieces a x z →
      (x = 4 ∧ z = 6) ∨ (x = 5 ∧ z = 7) := by decide
  rcases targets a x z aOther left first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (by decide)
  have backTarget : ∀ (c : Fin 6) (y : Fin 8), Before extensionAuditPieces c 7 y → y = 2 := by decide
  have dest := backTarget c y last
  subst y
  have endNoExtension : ∀ w : Fin 8, ¬ Before extensionAuditPieces 0 2 w := by decide
  obtain ⟨w,hw⟩ := extendRight
  exact (endNoExtension w hw).elim

/-- The selection of one start marks exactly one predecessor. -/
theorem extensionAuditCertificate :
    extensionAuditDeleted = {(1,3)} ∧
      FullSevenReturnErasureSafe extensionAuditParents extensionAuditPieces extensionAuditParent extensionAuditDeleted := by
  refine ⟨by decide,?_⟩
  have simple : ∀ i, (extensionAuditPieces i).Nodup := by decide
  have steps : ∀ i x y, Before extensionAuditPieces i x y →
      Before extensionAuditParents (extensionAuditParent i) x y := by decide
  have ordered : ∀ (i j : Fin 6) (x y : Fin 8), i < j → extensionAuditParent i = extensionAuditParent j →
      x ∈ extensionAuditPieces i → y ∈ extensionAuditPieces j →
      Before extensionAuditParents (extensionAuditParent i) x y := by decide
  have opposite : NoCrossedParentReturnUpTo extensionAuditParents extensionAuditPieces extensionAuditParent 1 :=
    oneStepSafe_of_table (by decide)
  exact fullSevenReturnErasureSafe_of_extension_cover extensionAuditParent simple
    (fun {_ _ _} => steps _ _ _) opposite
    (fun {_ _} => separated_of_indexed_order ordered) extensionAuditStarts ∅ extensionAuditCover

theorem extensionAudit_fullSeven :
    BridgeFree (Before (erasePieceIncidences extensionAuditPieces extensionAuditDeleted)) 7 := by
  have simple : ∀ i, (extensionAuditPieces i).Nodup := by decide
  have steps : ∀ i x y, Before extensionAuditPieces i x y →
      Before extensionAuditParents (extensionAuditParent i) x y := by decide
  have disjoint : ∀ (i j : Fin 6) (x : Fin 8), i ≠ j → extensionAuditParent i = extensionAuditParent j →
      x ∈ extensionAuditPieces i → x ∈ extensionAuditPieces j → False := by decide
  exact fullBridgeFree_after_seven_return_erasure extensionAuditParent simple (fun {_ _ _} => steps _ _ _)
    (fun {_ _ _} => disjoint _ _ _) (extensionAuditParents_fullFree 7) extensionAuditDeleted extensionAuditCertificate.2

private def firstReturnIncidences : Finset (Fin 6 × Fin 8) :=
  {(1,4),(0,0),(2,4),(2,6),(3,6),(3,0)}
private def secondReturnIncidences : Finset (Fin 6 × Fin 8) :=
  {(1,5),(0,2),(4,5),(4,7),(5,7),(5,2)}

/-- The two crossed returns use disjoint sets of incidences, so every
cover of all crossed returns erases at least two actual incidences. -/
theorem extensionAudit_crossedReturnCover_needs_two (deleted : Finset (Fin 6 × Fin 8))
    (cover : CrossedParentReturnIncidenceCover extensionAuditParents extensionAuditPieces extensionAuditParent
      2 deleted) : 2 ≤ (pieceIncidences extensionAuditPieces univ ∩ deleted).card := by
  have first := cover (i := 1) (j := 0) (d := 2) (by decide) (by decide) le_rfl
    ![4,6,0] ![2,3] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have second := cover (i := 1) (j := 0) (d := 2) (by decide) (by decide) le_rfl
    ![5,7,2] ![4,5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hit (r : Finset (Fin 6 × Fin 8)) (has : (r ∩ deleted).Nonempty)
      (within : ∀ (j : Fin 6) (v : Fin 8), (j,v) ∈ r → v ∈ extensionAuditPieces j) :
      ∃ x ∈ r, x ∈ pieceIncidences extensionAuditPieces univ ∩ deleted := by
    obtain ⟨⟨j,v⟩,hx⟩ := has
    obtain ⟨on,inD⟩ := mem_inter.mp hx
    exact ⟨(j,v),on,mem_inter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,within j v on⟩,inD⟩⟩
  have firstHit : (firstReturnIncidences ∩ deleted).Nonempty := by
    rcases first with h | h | ⟨t,h | h⟩
    · exact ⟨(1,4),mem_inter.mpr ⟨by decide,h⟩⟩
    · exact ⟨(0,0),mem_inter.mpr ⟨by decide,h⟩⟩
    · fin_cases t
      · exact ⟨(2,4),mem_inter.mpr ⟨by decide,h⟩⟩
      · exact ⟨(3,6),mem_inter.mpr ⟨by decide,h⟩⟩
    · fin_cases t
      · exact ⟨(2,6),mem_inter.mpr ⟨by decide,h⟩⟩
      · exact ⟨(3,0),mem_inter.mpr ⟨by decide,h⟩⟩
  have secondHit : (secondReturnIncidences ∩ deleted).Nonempty := by
    rcases second with h | h | ⟨t,h | h⟩
    · exact ⟨(1,5),mem_inter.mpr ⟨by decide,h⟩⟩
    · exact ⟨(0,2),mem_inter.mpr ⟨by decide,h⟩⟩
    · fin_cases t
      · exact ⟨(4,5),mem_inter.mpr ⟨by decide,h⟩⟩
      · exact ⟨(5,7),mem_inter.mpr ⟨by decide,h⟩⟩
    · fin_cases t
      · exact ⟨(4,7),mem_inter.mpr ⟨by decide,h⟩⟩
      · exact ⟨(5,2),mem_inter.mpr ⟨by decide,h⟩⟩
  obtain ⟨x,xIn,mx⟩ := hit firstReturnIncidences firstHit (by decide)
  obtain ⟨y,yIn,my⟩ := hit secondReturnIncidences secondHit (by decide)
  have apart : x ≠ y := fun same => disjoint_left.mp (by decide : Disjoint firstReturnIncidences secondReturnIncidences)
    xIn (same ▸ yIn)
  have both : ({x,y} : Finset (Fin 6 × Fin 8)) ⊆ pieceIncidences extensionAuditPieces univ ∩ deleted := by
    intro f hf
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact mx
    · exact my
  exact (card_pair apart).symm.le.trans (card_le_card both)

/-- The extra rows provide a river and the two steps needed outside the
crossed return and its extensions. -/
def extensionBridgeParents : Fin 6 → List (Fin 7) :=
  ![[0,1,2,3],[3,4],[4,0],[5,2],[1,6],[5,6]]
def extensionBridgePieces : Fin 7 → List (Fin 7) :=
  ![[0,1],[2,3],[3,4],[4,0],[5,2],[1,6],[5,6]]
def extensionBridgeParent : Fin 7 → Fin 6 := ![0,0,1,2,3,4,5]
private def extensionBridgeStarts : Finset (Fin 7 × Fin 7) := {(1,3)}
def extensionBridgeDeleted : Finset (Fin 7 × Fin 7) :=
  crossedExtensionDeletions extensionBridgePieces extensionBridgeStarts ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem extensionBridgeParents_search : ∀ (fuel row : Fin 6) (x y : Fin 7),
    Before extensionBridgeParents row x y →
    rainbowSearch extensionBridgeParents fuel.val
      ((List.finRange 6).filter fun i => decide (i ≠ row)) x y = false := by
  decide +kernel

theorem extensionBridgeParents_fullFree (cutoff : ℕ) : BridgeFree (Before extensionBridgeParents) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch extensionBridgeParents extensionBridgeParents_search d

/-- The original rows are full-free, and a separated split creates
a size-seven bridge. The detour and both extensions survive it. -/
theorem extensionBridgePieces_has_fullSeven : Nonempty (Bridge (Before extensionBridgePieces) 5) := by
  let vertices : Fin 7 → Fin 7 := ![5,2,3,4,0,1,6]
  let arcs : Fin 6 → Fin 7 := ![4,1,2,3,0,5]
  have verticesDistinct : Function.Injective vertices := by decide
  have arcsDistinct : Function.Injective arcs := by decide
  have riverDifferent : ∀ i, (6 : Fin 7) ≠ arcs i := by decide
  have steps : ∀ i, Before extensionBridgePieces (arcs i) (vertices i.castSucc) (vertices i.succ) := by decide
  exact ⟨⟨vertices,arcs,6,verticesDistinct,arcsDistinct,riverDifferent,by decide,steps⟩⟩

private theorem extensionBridgeCover :
    CrossedTwoStepExtensionCover extensionBridgeParents extensionBridgePieces extensionBridgeParent
      extensionBridgeStarts ∅ := by
  intro i j a c x y z apart same _ _ _ left right back _ _ extendLeft _
  have cross : ∀ (i j : Fin 7) (x y : Fin 7), i ≠ j →
      extensionBridgeParent i = extensionBridgeParent j →
      x ∈ extensionBridgePieces i → y ∈ extensionBridgePieces j →
      Before extensionBridgeParents (extensionBridgeParent i) y x → i = 1 ∧ j = 0 := by decide
  obtain ⟨rfl,rfl⟩ := cross i j x y apart same left right back
  have successor : ∀ u x : Fin 7, Before extensionBridgePieces 1 u x → x = 3 := by decide
  obtain ⟨u,hu⟩ := extendLeft
  have atEnd := successor u x hu
  subst x
  exact Or.inl (by decide)

/-- One predecessor deletion removes the size-seven obstruction. The
two-step crossed return itself remains in the surviving pieces. -/
theorem extensionBridge_repaired :
    extensionBridgeDeleted = {(1,2)} ∧
      BridgeFree (Before (erasePieceIncidences extensionBridgePieces extensionBridgeDeleted)) 7 ∧
      ¬ NoCrossedTwoStepReturn extensionBridgeParents
        (erasePieceIncidences extensionBridgePieces extensionBridgeDeleted) extensionBridgeParent := by
  refine ⟨by decide,?_,?_⟩
  · have simple : ∀ i, (extensionBridgePieces i).Nodup := by decide
    have steps : ∀ i x y, Before extensionBridgePieces i x y →
        Before extensionBridgeParents (extensionBridgeParent i) x y := by decide
    have disjoint : ∀ (i j : Fin 7) (x : Fin 7), i ≠ j → extensionBridgeParent i = extensionBridgeParent j →
        x ∈ extensionBridgePieces i → x ∈ extensionBridgePieces j → False := by decide
    have order : ∀ (i j : Fin 7) (x y : Fin 7), i < j → extensionBridgeParent i = extensionBridgeParent j →
        x ∈ extensionBridgePieces i → y ∈ extensionBridgePieces j →
        Before extensionBridgeParents (extensionBridgeParent i) x y := by decide
    have opposite : NoCrossedParentReturnUpTo extensionBridgeParents extensionBridgePieces extensionBridgeParent 1 :=
      oneStepSafe_of_table (by decide)
    have safe := fullSevenReturnErasureSafe_of_extension_cover extensionBridgeParent simple
      (fun {_ _ _} => steps _ _ _) opposite
      (fun {_ _} => separated_of_indexed_order order) extensionBridgeStarts ∅ extensionBridgeCover
    exact fullBridgeFree_after_seven_return_erasure extensionBridgeParent simple (fun {_ _ _} => steps _ _ _)
      (fun {_ _ _} => disjoint _ _ _) (extensionBridgeParents_fullFree 7) extensionBridgeDeleted safe
  · intro noReturn
    have keep {i x} (on : x ∈ extensionBridgePieces i) (ok : (i,x) ∉ extensionBridgeDeleted) :
        x ∈ erasePieceIncidences extensionBridgePieces extensionBridgeDeleted i :=
      mem_erasePieceIncidences.mpr ⟨on,ok⟩
    have simple : ∀ i, (extensionBridgePieces i).Nodup := by decide
    have keepStep {i x y} (step : Before extensionBridgePieces i x y)
        (left : (i,x) ∉ extensionBridgeDeleted) (right : (i,y) ∉ extensionBridgeDeleted) :
        Before (erasePieceIncidences extensionBridgePieces extensionBridgeDeleted) i x y :=
      (listBefore_sublist_iff (simple i) (erasePieceIncidences_sublist _ _ _)
        (keep step.1 left) (keep step.2.1 right)).mpr step
    exact noReturn (i := 1) (j := 0) (a := 2) (c := 3) (x := 3) (y := 0) (z := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (keep (by decide) (by decide)) (keep (by decide) (by decide)) (by decide)
      (keepStep (by decide) (by decide) (by decide)) (keepStep (by decide) (by decide) (by decide))

end OnlineReachabilityPreservers.SourceAudit
