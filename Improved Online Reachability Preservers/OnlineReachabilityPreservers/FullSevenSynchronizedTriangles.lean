import OnlineReachabilityPreservers.CyclicSplits
import OnlineReachabilityPreservers.HalfSixDisjointTriangles
import OnlineReachabilityPreservers.SynchronizedPathSplits

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Mirroring opposite cuts preserves the full-seven exclusion if no
directed triangle uses three different parent rows. -/
theorem packedPathPiece_fullFree_seven_of_no_distinct_row_triangle {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    (indexes : PackedPathRanks paths) (free : BridgeFree (Before paths) 7)
    (triangleFree : IsEmpty (DirectedRowTriangle paths)) (selected : Finset (PackedBoundary paths)) :
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    BridgeFree (Before (packedPathPiece indexes cuts)) 7 := by
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  have three : BridgeFree (Before paths) 3 := fun _ small => free (small.trans (by decide))
  have step {i x y} (comparison : Before pieces i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun i : PackedBlockIndex cuts => paths (parent i))
      (simple i.fst) List.filter_sublist comparison
  refine fullBridgeFree_of_opposite_and_two_step_safe_split parent (fun {_ _ _} => step)
    (fun {_ _ _} apart same onX onY => apart (packedPathPiece_disjoint indexes cuts same onX onY))
    (fun {_ _ _ _ _} same apart xy yx left right =>
      packedPathPiece_opposite_safe simple indexes three selected same apart xy yx left right) ?_ free le_rfl
  intro i j a c x y z _ _ otherA otherC apart _ _ reverse first last
  exact triangleFree.false (DirectedRowTriangle.ofSteps apart otherA.symm otherC.symm (step first) (step last) reverse)

end OnlineReachabilityPreservers
