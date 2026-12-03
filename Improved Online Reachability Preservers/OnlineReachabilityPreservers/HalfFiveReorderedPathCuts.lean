import OnlineReachabilityPreservers.HalfFivePathCleaning

/-! Reorder labels for selecting path blocks when opposite comparisons
have aligned ranks. Every selected piece keeps its original path order. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Keep the auxiliary block's vertex set in the original path order. -/
def reorderedPathPieces {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths order : I → List V) (L : ℕ) (b : ListBlockIndex order L) : List V :=
  (paths b.fst).filter fun x => decide ((order b.fst).idxOf x / L = b.snd.val)

theorem reorderedPathPieces_sublist {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths order : I → List V) (L : ℕ) (b : ListBlockIndex order L) :
    (reorderedPathPieces paths order L b).Sublist (paths b.fst) := List.filter_sublist

theorem reorderedPathPieces_mem {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths order : I → List V} (perm : ∀ i, (order i).Perm (paths i))
    {L : ℕ} {b : ListBlockIndex order L} {x : V} :
    x ∈ reorderedPathPieces paths order L b ↔ x ∈ splitListPaths order L b := by
  simp [reorderedPathPieces, splitListPaths, mem_localPathBlock, (perm b.fst).mem_iff]

theorem reorderedPathPieces_length {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths order : I → List V} (perm : ∀ i, (order i).Perm (paths i))
    (L : ℕ) (b : ListBlockIndex order L) :
    (reorderedPathPieces paths order L b).length = (splitListPaths order L b).length :=
  ((perm b.fst).symm.filter _).length_eq

/-- Both endpoints of every opposite comparison receive aligned ranks. -/
def AlignedOppositeRanks {I V : Type*} [LinearOrder V] (paths order : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x →
    (order i).idxOf x = (order j).idxOf x ∧ (order i).idxOf y = (order j).idxOf y

theorem reorderedPathBlock_eq {I V : Type*} [LinearOrder I] [LinearOrder V]
    {order : I → List V} {L : ℕ} {a b : ListBlockIndex order L}
    (parent : a.fst = b.fst) (index : a.snd.val = b.snd.val) : a = b := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  change i = j at parent
  subst j
  obtain rfl := Fin.ext index
  rfl

theorem no_oppositeWidthConflict_reorderedPathPieces {n p : ℕ}
    (paths order : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (perm : ∀ i, (order i).Perm (paths i)) (aligned : AlignedOppositeRanks paths order) (L : ℕ)
    {a b : ListBlockIndex order L × Fin n} :
    ¬ OppositeWidthConflict paths (reorderedPathPieces paths order L) Sigma.fst a b := by
  let pieces := reorderedPathPieces paths order L
  have lift {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex order L => paths j.fst)
      (simple i.fst) (reorderedPathPieces_sublist paths order L i) step
  have block {i : ListBlockIndex order L} {x : Fin n} (on : x ∈ pieces i) :
      (order i.fst).idxOf x / L = i.snd.val :=
    (mem_localPathBlock.mp ((reorderedPathPieces_mem perm).mp on)).2
  intro edge
  have first := block edge.left_mem
  have second := block edge.right_mem
  rcases edge with ⟨same,_,x,⟨i,diff,parent,on,_,forward,reverse⟩ |
    ⟨j,diff,parent,on,_,forward,reverse⟩⟩
  · obtain ⟨alignX, alignEnd⟩ := aligned forward (same.symm ▸ lift reverse)
    have across := block on
    have within := block reverse.2.1
    have sameAcross := congrArg (fun r => (order r).idxOf x / L) parent
    have across' := sameAcross.symm.trans across
    rw [← alignX] at within
    rw [← same, ← alignEnd, first] at second
    exact diff (reorderedPathBlock_eq parent (across'.symm.trans (within.trans second.symm)))
  · obtain ⟨alignX, alignEnd⟩ := aligned (lift forward) (same.symm ▸ reverse)
    have across := block on
    have within := block forward.1
    have sameAcross := congrArg (fun r => (order r).idxOf x / L) parent
    have across' := sameAcross.symm.trans across
    rw [← alignX] at across'
    rw [← same, ← alignEnd, first] at second
    exact diff (reorderedPathBlock_eq parent (across'.symm.trans (within.trans second)))

/-- An aligned auxiliary ordering yields half-five-free pieces without
erasing any incidences at path cuts. -/
theorem reorderedPathPieces_halfFive {n p : ℕ} (paths order : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (perm : ∀ i, (order i).Perm (paths i))
    (free : HalfBridgeFree (Before paths) 5) (aligned : AlignedOppositeRanks paths order) (L : ℕ) :
    HalfBridgeFree (Before (reorderedPathPieces paths order L)) 5 := by
  classical
  let pieces := reorderedPathPieces paths order L
  have pieceSimple (i : ListBlockIndex order L) : (pieces i).Nodup :=
    (reorderedPathPieces_sublist paths order L i).nodup (simple i.fst)
  have lift {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex order L => paths j.fst)
      (simple i.fst) (reorderedPathPieces_sublist paths order L i) step
  have apart {i j x} (diff : i ≠ j) (same : i.fst = j.fst) (left : x ∈ pieces i)
      (right : x ∈ pieces j) : False :=
    splitListPaths_disjoint diff same ((reorderedPathPieces_mem perm).mp left)
      ((reorderedPathPieces_mem perm).mp right)
  have kept := eraseOppositeWidthConflicts_halfFree free pieceSimple
    (block_parent_mono (fun i => (order i).toFinset) L) (fun {_ _ _} => lift)
    (fun {_ _ _} => apart) ∅ (fun {_ _} edge =>
      (no_oppositeWidthConflict_reorderedPathPieces paths order simple perm aligned L edge).elim)
  have equal : erasePieceIncidences pieces ∅ = pieces := by
    funext i
    simp [erasePieceIncidences]
  change HalfBridgeFree (Before pieces) 5
  rw [← equal]
  exact kept

/-- Dense row-budget fitting uses only the ordinary block length profile. -/
theorem trimReorderedPathPieces_at_original_width {n p : ℕ} (paths order : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (perm : ∀ i, (order i).Perm (paths i))
    (hp : 0 < p) (dense : 8 * p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let L := 4 * M / p
    ∃ B : Finset (ListBlockIndex order L), B.card ≤ p ∧
      29 * M ≤ 31 * ∑ i ∈ B, (reorderedPathPieces paths order L i).length := by
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  have converted : (∑ i, (order i).length) = M := sum_congr rfl (fun i _ => (perm i).length_eq)
  have orderedSimple (i : Fin p) : (order i).Nodup := (perm i).symm.nodup (simple i)
  have dense' : 8 * p ≤ ∑ i, (order i).length := by simpa only [converted] using dense
  have fitted := trimSplitListPaths_at_original_width order orderedSimple hp dense'
  rw [converted] at fitted
  obtain ⟨B,budget,cost⟩ := fitted
  have count : (∑ i ∈ univ \ B, (splitListPaths order L i).length) +
      (∑ i ∈ B, (splitListPaths order L i).length) = M := by
    rw [sum_sdiff (subset_univ B), splitListPaths_size order orderedSimple, converted]
  change 31 * (∑ i ∈ univ \ B, (splitListPaths order L i).length) ≤ 2 * M at cost
  refine ⟨B,budget,?_⟩
  simp only [reorderedPathPieces_length perm]
  change 29 * M ≤ 31 * (∑ i ∈ B, (splitListPaths order L i).length)
  omega


end OnlineReachabilityPreservers
