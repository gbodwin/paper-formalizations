import OnlineReachabilityPreservers.FullSevenSynchronizedTriangles

/-! Synchronized cuts cannot open a triangle with a common corner. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] [LinearOrder I] {paths : I → List V}

theorem packedPathBlock_le_of_opposite (indexes : PackedPathRanks paths)
    (free : BridgeFree (Before paths) 3) (cuts : Finset (PackedBoundary paths))
    {a b : I} (apart : a ≠ b) {x y : V}
    (xy : Before paths a x y) (yx : Before paths b y x) :
    packedPathBlock indexes cuts a x ≤ packedPathBlock indexes cuts a y := by
  have aux {s t : V} (h : OppositeNeighbors paths a b s t) :
      packedPathBlock indexes cuts a s ≤ packedPathBlock indexes cuts a t := by
    rw [packedPathBlock_mem indexes cuts h.2.1.1,packedPathBlock_mem indexes cuts h.2.1.2.1]
    apply rankBlock_mono
    exact Fin.le_iff_val_le_val.mpr ((Nat.le_succ _).trans_eq (indexes.adjacent h).symm)
  have track := oppositeNeighbors_connect free apart xy yx
  clear xy yx
  induction track with
  | single h => exact aux h
  | tail _ h ih => exact ih.trans (aux h)

/-- If row P contains the opposite corner z of a directed triangle, its
edge stays together exactly when both of the other edges do. -/
theorem synchronized_center_iff (indexes : PackedPathRanks paths)
    (free : BridgeFree (Before paths) 3) (selected : Finset (PackedBoundary paths))
    {P Q T : I} {x y z : V} (pq : P ≠ Q) (pt : P ≠ T)
    (xy : Before paths P x y) (yz : Before paths Q y z) (zx : Before paths T z x)
    (on : z ∈ paths P) :
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    let block := packedPathBlock indexes cuts
    block P x = block P y ↔ block Q y = block Q z ∧ block T z = block T x := by
  intro cuts block
  have xz : Before paths P x z :=
    (listBefore_total (paths := paths) (i := P) xy.1 on (listBefore_ne zx).symm).resolve_right
      (fun h => no_parallel_list_steps free.halfFree (by decide) pt h zx)
  have zy : Before paths P z y :=
    (listBefore_total (paths := paths) (i := P) on xy.2.1 (listBefore_ne yz).symm).resolve_right
      (fun h => no_parallel_list_steps free.halfFree (by decide) pq h yz)
  have lo : block P x ≤ block P z := packedPathBlock_le_of_opposite indexes free cuts pt xz zx
  have hi : block P z ≤ block P y := packedPathBlock_le_of_opposite indexes free cuts pq zy yz
  have l : block P x = block P z ↔ block T z = block T x :=
    oppositePath_blocks_eq_iff indexes free selected pt xz zx
  have r : block P z = block P y ↔ block Q y = block Q z :=
    oppositePath_blocks_eq_iff indexes free selected pq zy yz
  rw [← l,← r]
  omega

/-- Every directed triangle with three different owners has a corner
belonging to all three rows. -/
def DirectedTrianglesHaveCommonCorner (paths : I → List V) : Prop :=
  ∀ ⦃P Q T x y z⦄, P ≠ Q → P ≠ T → Q ≠ T →
    Before paths P x y → Before paths Q y z → Before paths T z x →
    z ∈ paths P ∨ x ∈ paths Q ∨ y ∈ paths T

end OnlineReachabilityPreservers
