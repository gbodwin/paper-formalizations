import OnlineReachabilityPreservers.FullSevenSynchronizedCenter
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Check surviving triangles in the original family, even after removing a center. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

def OriginalCenter {I V : Type*} [DecidableEq V] (paths kept : I → List V) : Prop :=
  ∀ ⦃P Q T x y z⦄, P ≠ Q → P ≠ T → Q ≠ T →
    Before kept P x y → Before kept Q y z → Before kept T z x →
    z ∈ paths P ∨ x ∈ paths Q ∨ y ∈ paths T

theorem packedPathPiece_fullFree_seven_of_original_center {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    (indexes : PackedPathRanks paths) (free : BridgeFree (Before paths) 7)
    {kept : I → List V} (sub : ∀ i, (kept i).Sublist (paths i))
    (center : OriginalCenter paths kept) (selected : Finset (PackedBoundary paths)) :
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    ∀ small : PackedBlockIndex cuts → List V,
      (∀ j, (small j).Sublist (packedPathPiece indexes cuts j)) →
      (∀ j, (small j).Sublist (kept j.fst)) → BridgeFree (Before small) 7 := by
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  have three : BridgeFree (Before paths) 3 := fun _ small => free (small.trans (by decide))
  have step {i x y} (comparison : Before pieces i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun i : PackedBlockIndex cuts => paths (parent i))
      (simple i.fst) List.filter_sublist comparison
  intro _ small part keep
  have inside {i x y} (h : Before small i x y) : Before pieces i x y :=
    listBefore_of_sublist (packedPathPiece_simple simple indexes cuts i) (part i) h
  have survived {i x y} (h : Before small i x y) : Before kept (parent i) x y :=
    listBefore_of_sublist (paths := fun i => kept (parent i)) (cut := small)
      ((sub _).nodup (simple _)) (keep i) h
  refine fullBridgeFree_of_opposite_and_two_step_safe_split parent (fun {_ _ _} h => step (inside h))
    (fun {_ _ _} apart same onX onY => apart (packedPathPiece_disjoint indexes cuts same ((part _).subset onX) ((part _).subset onY)))
    (fun {_ _ _ _ _} same apart xy yx left right =>
      packedPathPiece_opposite_safe simple indexes three selected same apart xy (inside yx) ((part _).subset left) ((part _).subset right)) ?_ free le_rfl
  intro i j a c x y z ne same otherA otherC apart hx hy reverse hfirst hlast
  have first := inside hfirst
  have last := inside hlast
  have back : Before kept (parent i) y x := by
    have onY : y ∈ kept (parent i) := same.symm ▸ (keep j).subset hy
    rcases listBefore_total (paths := kept) (i := parent i) onY ((keep i).subset hx)
        (listBefore_ne reverse) with h|h
    · exact h
    have bad := listBefore_of_sublist (paths := paths) (cut := kept) (simple (parent i)) (sub _) h
    exact (reverse.2.2.not_ge bad.2.2.le).elim
  let block := packedPathBlock indexes cuts
  have eqA : block (parent a) x = block (parent a) z :=
    ((mem_packedPathPiece indexes cuts a x).mp first.1).2.trans
      ((mem_packedPathPiece indexes cuts a z).mp first.2.1).2.symm
  have eqC : block (parent c) z = block (parent c) y :=
    ((mem_packedPathPiece indexes cuts c z).mp last.1).2.trans
      ((mem_packedPathPiece indexes cuts c y).mp last.2.1).2.symm
  have together : block (parent i) y = block (parent i) x := by
    rcases center otherA otherC apart back (survived hfirst) (survived hlast) with h|h|h
    · exact (synchronized_center_iff indexes three selected otherA otherC reverse
        (step first) (step last) h).mpr ⟨eqA,eqC⟩
    · exact ((synchronized_center_iff indexes three selected apart otherA.symm
        (step first) (step last) reverse h).mp eqA).2
    exact ((synchronized_center_iff indexes three selected otherC.symm apart.symm
      (step last) reverse (step first) h).mp eqC).1
  have on : y ∈ pieces i := (mem_packedPathPiece indexes cuts i y).mpr
    ⟨reverse.1,together.trans ((mem_packedPathPiece indexes cuts i x).mp ((part i).subset hx)).2⟩
  exact ne (packedPathPiece_disjoint indexes cuts same on ((part j).subset hy))

theorem packedPathPiece_fullFree_seven_of_common_corner {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    (indexes : PackedPathRanks paths) (free : BridgeFree (Before paths) 7)
    (center : DirectedTrianglesHaveCommonCorner paths) (selected : Finset (PackedBoundary paths)) :
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    BridgeFree (Before (packedPathPiece indexes cuts)) 7 := by
  intro cuts
  exact packedPathPiece_fullFree_seven_of_original_center simple indexes free
    (fun i => List.Sublist.refl (paths i)) center selected (packedPathPiece indexes cuts)
    (fun _ => List.Sublist.refl _) (fun _ => List.filter_sublist)

end OnlineReachabilityPreservers
