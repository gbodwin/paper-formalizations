import OnlineReachabilityPreservers.FullSevenExtendedIncidenceCover
import OnlineReachabilityPreservers.RainbowListSearch

/-! Two occupied deletions on supporting rows can cost less than a single endpoint extension charge. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex
local notation "Before" => BeforeIn
local instance decidableDetourBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

def detourCoverAuditRows : Fin 4 → List (Fin 17) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[9,5],[13,16],[16,2]]

abbrev DetourCoverAuditIndex := ListBlockIndex detourCoverAuditRows 8
abbrev detourCoverAuditPieces := splitListPaths detourCoverAuditRows 8
private abbrev J := DetourCoverAuditIndex
private abbrev rows := detourCoverAuditRows
private abbrev pieces := detourCoverAuditPieces

def detourCoverAuditEarly : J := ⟨0,⟨0,by decide⟩⟩
def detourCoverAuditLate : J := ⟨0,⟨1,by decide⟩⟩
def detourCoverAuditOpposite : J := ⟨1,⟨0,by decide⟩⟩
def detourCoverAuditFirst : J := ⟨2,⟨0,by decide⟩⟩
def detourCoverAuditLast : J := ⟨3,⟨0,by decide⟩⟩

private abbrev early := detourCoverAuditEarly
private abbrev late := detourCoverAuditLate
private abbrev opposite := detourCoverAuditOpposite
private abbrev leg₁ := detourCoverAuditFirst
private abbrev leg₂ := detourCoverAuditLast

def detourCoverAuditMask : Finset (J × Fin 17) := {(opposite,9),(leg₁,16)}
private abbrev mask := detourCoverAuditMask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem originalSearch : ∀ (fuel row : Fin 4) (x y : Fin 17), Before rows row x y →
    rainbowSearch rows fuel.val ((List.finRange 4).filter fun i => decide (i ≠ row)) x y = false := by
  decide +kernel

theorem detourCoverAudit_original_fullFree (cutoff : ℕ) : BridgeFree (Before rows) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch rows originalSearch d

/-- The prescribed width-eight split creates an actual size-five bridge. -/
theorem detourCoverAudit_split_has_fullFive : Nonempty (Bridge (Before pieces) 3) := by
  let vertices : Fin 5 → Fin 17 := ![9,13,16,2,5]
  let arcs : Fin 4 → J := ![late,leg₁,leg₂,early]
  have vd : Function.Injective vertices := by decide
  have ad : Function.Injective arcs := by decide
  have rd : ∀ i, opposite ≠ arcs i := by decide
  have steps : ∀ i, Before pieces (arcs i) (vertices i.castSucc) (vertices i.succ) := by decide
  exact ⟨⟨vertices,arcs,opposite,vd,ad,rd,by decide,steps⟩⟩

private theorem onMain (i j : J) : i ≠ j → i.fst = j.fst → i.fst = 0 := by
  revert i j
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 3000 in
private theorem outwardShape (a : J) (x z : Fin 17) : a.fst ≠ 0 → x ∈ rows 0 → Before pieces a x z →
    (a = opposite ∧ x = 9 ∧ z = 5) ∨ (a = leg₁ ∧ x = 13 ∧ z = 16) := by
  revert a x z
  decide +kernel

private theorem onlyOpposite : CrossedOppositeIncidenceCover rows pieces Sigma.fst mask := by
  intro i j q x y apart same different _ _ back forward
  have row := onMain i j apart same
  rcases outwardShape q x y (row ▸ different.symm) (row ▸ back.2.1) forward with
    ⟨rfl,rfl,_⟩ | ⟨rfl,_,rfl⟩
  · exact Or.inr (Or.inl (by decide))
  · have impossible : (16 : Fin 17) ∉ rows 0 := by decide
    exact (impossible (row ▸ back.1)).elim

private theorem coversExtension : ExtendedCrossedReturnIncidenceCover rows pieces Sigma.fst mask := by
  intro i j a c u x z y w apart same aOther cOther different left first last _ _
  have row := onMain i j apart same
  have xOn : x ∈ rows 0 := row ▸ (mem_localPathBlock.mp left.2.1).1
  rcases outwardShape a x z (row ▸ aOther.symm) xOn first with ⟨_,_,rfl⟩ | ⟨rfl,_,rfl⟩
  · have none : ∀ (q : J) (v : Fin 17), q.fst ≠ 0 → ¬ Before pieces q 5 v := by decide
    exact (none c y (row ▸ cOther.symm) last).elim
  · exact ⟨(leg₁,16),mem_inter.mpr ⟨by simp [extendedCrossedReturnIncidences],by decide⟩⟩

private theorem endpoint_charge_ge_of_pair {I J' V : Type*} [DecidableEq J']
    [LinearOrder V] [Fintype I] [DecidableEq I] [Fintype J'] [Fintype V]
    (paths : I → List V) (pieces : J' → List V) (parent : J' → I) {i j : J'} {x y : V}
    (same : parent i = parent j) (onX : x ∈ pieces i) (onY : y ∈ pieces j)
    (actual : ((i,x),(j,y)) ∈ extendibleCrossingPairs paths pieces parent) :
    min ((pieces i).idxOf x) ((pieces j).length-((pieces j).idxOf y+1)) ≤
      groupedExtensionCharge paths pieces parent parent := by
  let pairs := extendibleCrossingPairs paths pieces parent
  let group (c : I) := (univ : Finset J').filter fun k => parent k = c
  let A (c : I) := ∑ k ∈ group c, extensionPrefixLength pieces (pairs.image Prod.fst) k
  let B (c : I) := ∑ k ∈ group c, extensionSuffixLength pieces (pairs.image Prod.snd) k
  have prefixCost : (pieces i).idxOf x ≤ A (parent i) := by
    have member : (i,x) ∈ (pairs.image Prod.fst).filter
        (fun a => a.1 = i ∧ a.2 ∈ pieces i) :=
      mem_filter.mpr ⟨mem_image_of_mem Prod.fst actual,rfl,onX⟩
    have own : (pieces i).idxOf x ≤ extensionPrefixLength pieces (pairs.image Prod.fst) i :=
      le_sup (f := fun a => (pieces i).idxOf a.2) member
    exact own.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  have suffixCost : (pieces j).length-((pieces j).idxOf y+1) ≤ B (parent i) := by
    have member : (j,y) ∈ (pairs.image Prod.snd).filter
        (fun a => a.1 = j ∧ a.2 ∈ pieces j) :=
      mem_filter.mpr ⟨mem_image_of_mem Prod.snd actual,rfl,onY⟩
    have own : (pieces j).length-((pieces j).idxOf y+1) ≤ extensionSuffixLength pieces (pairs.image Prod.snd) j :=
      le_sup (f := fun a => (pieces j).length - ((pieces j).idxOf a.2+1)) member
    exact own.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,same.symm⟩))
  have one : min (A (parent i)) (B (parent i)) ≤ ∑ c, min (A c) (B c) :=
    single_le_sum (f := fun c : I => min (A c) (B c)) (fun _ _ => Nat.zero_le _) (mem_univ (parent i))
  exact (min_le_min prefixCost suffixCost).trans one

set_option maxRecDepth 8192 in
/-- The original endpoint charge is at least five. The crossing
13→16→2 can extend on both pieces, and each endpoint has five marks. -/
theorem detourCoverAudit_endpoint_charge_ge :
    5 ≤ groupedExtensionCharge rows pieces Sigma.fst Sigma.fst := by
  have actual : ((late,13),(early,2)) ∈ extendibleCrossingPairs rows pieces Sigma.fst := by
    simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and]
    refine ⟨by decide,by decide,by decide,⟨12,by decide⟩,⟨3,by decide⟩,leg₁,leg₂,16,
      by decide,by decide,by decide,by decide,by decide⟩
  have bound := endpoint_charge_ge_of_pair rows pieces Sigma.fst
    (show late.fst = early.fst from rfl) (show (13 : Fin 17) ∈ pieces late by decide)
    (show (2 : Fin 17) ∈ pieces early by decide) actual
  have value : min ((pieces late).idxOf 13) ((pieces early).length-((pieces early).idxOf 2+1)) = 5 :=
    by decide
  exact value ▸ bound

/-- Two occupied supporting incidences cover both kinds of return. -/
theorem detourCoverAudit_repaired :
    (pieceIncidences pieces univ ∩ mask).card = 2 ∧
    BridgeFree (Before (erasePieceIncidences pieces mask)) 7 := by
  have pathsSimple : ∀ i, (rows i).Nodup := by decide
  have piecesSimple (i : J) : (pieces i).Nodup :=
    List.filter_sublist.nodup (pathsSimple i.fst)
  have safe := fullSevenReturnErasureSafe_of_incidence_covers piecesSimple
    (fun {_ _} apart same => (listBlocks_ordered rows 8 apart same).imp id
      (fun backward {_ _} x y => backward y x)) mask onlyOpposite coversExtension
  refine ⟨?_,fullBridgeFree_after_seven_return_erasure (fun j : J => j.fst) piecesSimple
    (fun {_ _ _} => splitPath_step pathsSimple) (fun {_ _ _} => splitListPaths_disjoint)
    (detourCoverAudit_original_fullFree 7) mask safe⟩
  have live : mask ⊆ pieceIncidences pieces univ := by
    intro a on
    simp only [detourCoverAuditMask,mem_insert,mem_singleton] at on
    rcases on with rfl | rfl
    · exact mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
    · exact mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
  rw [inter_eq_right.mpr live]
  decide

end OnlineReachabilityPreservers.SourceAudit
