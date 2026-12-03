import Mathlib.Data.List.Lex
import OnlineReachabilityPreservers.HalfFivePathCleaning

/-! Align path cuts on complete reverse pairs while preserving original row order. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- The same orientation is used for a list and for its reverse. -/
def widthCanonicalRow {V : Type*} [LinearOrder V] (row : List V) : List V :=
  min row row.reverse

@[simp] theorem widthCanonicalRow_reverse {V : Type*} [LinearOrder V] (row : List V) :
    widthCanonicalRow row.reverse = widthCanonicalRow row := by
  simp [widthCanonicalRow,min_comm]

theorem widthCanonicalRow_eq_or_reverse {V : Type*} [LinearOrder V] (row : List V) :
    widthCanonicalRow row = row ∨ widthCanonicalRow row = row.reverse := (min_cases row row.reverse).imp And.left And.left

@[simp] theorem widthCanonicalRow_length {V : Type*} [LinearOrder V] (row : List V) :
    (widthCanonicalRow row).length=row.length := by
  rcases widthCanonicalRow_eq_or_reverse row with h | h <;> simp [h]

@[simp] theorem widthCanonicalRow_mem {V : Type*} [LinearOrder V] (row : List V) (x : V) :
    x∈widthCanonicalRow row ↔ x∈row := by
  rcases widthCanonicalRow_eq_or_reverse row with h | h <;> simp [h]

theorem widthCanonicalRow_simple {V : Type*} [LinearOrder V] {row : List V} (simple : row.Nodup) :
    (widthCanonicalRow row).Nodup := by
  rcases widthCanonicalRow_eq_or_reverse row with h | h <;> simpa [h] using simple

abbrev CanonicalPathBlockIndex {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (L : ℕ) :=
  ListBlockIndex (fun i => widthCanonicalRow (paths i)) L

/-- Membership is chosen in the canonical orientation. Each piece keeps
the order of the original row even when it was oriented backwards for cutting. -/
def canonicalPathPieces {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (L : ℕ) (i : CanonicalPathBlockIndex paths L) : List V :=
  (paths i.fst).filter fun x => decide ((widthCanonicalRow (paths i.fst)).idxOf x/L=i.snd.val)

theorem canonicalPathPieces_sublist {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (L : ℕ) (i : CanonicalPathBlockIndex paths L) :
    (canonicalPathPieces paths L i).Sublist (paths i.fst) := List.filter_sublist

theorem canonicalPathPieces_mem {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths : I → List V} {L : ℕ} {i : CanonicalPathBlockIndex paths L} {x : V} :
    x∈canonicalPathPieces paths L i ↔
      x∈splitListPaths (fun j => widthCanonicalRow (paths j)) L i := by
  simp [canonicalPathPieces,splitListPaths,mem_localPathBlock]

theorem canonicalPathPieces_length {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (L : ℕ) (i : CanonicalPathBlockIndex paths L) :
    (canonicalPathPieces paths L i).length =
      (splitListPaths (fun j => widthCanonicalRow (paths j)) L i).length := by
  let keep (x : V) := decide ((widthCanonicalRow (paths i.fst)).idxOf x/L=i.snd.val)
  change ((paths i.fst).filter keep).length = ((widthCanonicalRow (paths i.fst)).filter keep).length
  rcases widthCanonicalRow_eq_or_reverse (paths i.fst) with forward | backward
  · exact (congrArg (fun row => (row.filter keep).length) forward).symm
  · calc
      _ = (((paths i.fst).reverse).filter keep).length := by rw [List.filter_reverse,List.length_reverse]
      _ = _ := (congrArg (fun row => (row.filter keep).length) backward).symm

private theorem canonicalPathBlock_eq {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths : I → List V} {L : ℕ} {a b : CanonicalPathBlockIndex paths L}
    (parent : a.fst=b.fst) (index : a.snd.val=b.snd.val) : a=b := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  change i=j at parent
  subst j
  obtain rfl := Fin.ext index
  rfl

/-- In this class, each oppositely ordered common comparison comes
from two complete reverse rows. -/
def CompleteReverseComparisons {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → paths j=(paths i).reverse

/-- Complete reverse comparisons cannot straddle just one of the two cuts. -/
theorem no_oppositeWidthConflict_canonicalPathPieces {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (complete : CompleteReverseComparisons paths) (L : ℕ)
    {a b : CanonicalPathBlockIndex paths L × Fin n} :
    ¬ OppositeWidthConflict paths (canonicalPathPieces paths L) Sigma.fst a b := by
  let pieces := canonicalPathPieces paths L
  have lift {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : CanonicalPathBlockIndex paths L => paths j.fst)
      (simple i.fst) (canonicalPathPieces_sublist paths L i) step
  have block {i : CanonicalPathBlockIndex paths L} {x : Fin n} (on : x∈pieces i) :
      (widthCanonicalRow (paths i.fst)).idxOf x/L=i.snd.val :=
    (mem_localPathBlock.mp (canonicalPathPieces_mem.mp on)).2
  intro edge
  have first := block edge.left_mem
  have second := block edge.right_mem
  rcases edge with ⟨same,_,x,⟨i,diff,parent,on,_,forward,reverse⟩ |
    ⟨j,diff,parent,on,_,forward,reverse⟩⟩
  · have reverseRow := complete forward (same.symm ▸ lift reverse)
    have align : widthCanonicalRow (paths b.1.fst)=widthCanonicalRow (paths a.1.fst) := by
      rw [reverseRow,widthCanonicalRow_reverse]
    have across := block on
    have within := block reverse.2.1
    have sameAcross := congrArg (fun r => (widthCanonicalRow (paths r)).idxOf x/L) parent
    have across' := sameAcross.symm.trans across
    rw [align] at within second
    rw [← same,first] at second
    exact diff (canonicalPathBlock_eq parent (across'.symm.trans (within.trans second.symm)))
  · have reverseRow := complete (lift forward) (same.symm ▸ reverse)
    have align : widthCanonicalRow (paths b.1.fst)=widthCanonicalRow (paths a.1.fst) := by
      rw [reverseRow,widthCanonicalRow_reverse]
    have across := block on
    have within := block forward.1
    have sameAcross := congrArg (fun r => (widthCanonicalRow (paths r)).idxOf x/L) parent
    have across' := sameAcross.symm.trans across
    rw [align] at across'
    rw [align,← same,first] at second
    exact diff (canonicalPathBlock_eq parent (across'.symm.trans (within.trans second)))

/-- For complete reverse comparisons, the aligned split preserves
half-five exclusion without any deletion for the path cuts. -/
theorem canonicalPathPieces_halfFive {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (complete : CompleteReverseComparisons paths) (L : ℕ) :
    HalfBridgeFree (Before (canonicalPathPieces paths L)) 5 := by
  classical
  let canonical := fun i => widthCanonicalRow (paths i)
  let pieces := canonicalPathPieces paths L
  have pieceSimple (i : CanonicalPathBlockIndex paths L) : (pieces i).Nodup :=
    (canonicalPathPieces_sublist paths L i).nodup (simple i.fst)
  have lift {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : CanonicalPathBlockIndex paths L => paths j.fst)
      (simple i.fst) (canonicalPathPieces_sublist paths L i) step
  have apart {i j x} (diff : i≠j) (same : i.fst=j.fst) (left : x∈pieces i) (right : x∈pieces j) : False :=
    splitListPaths_disjoint diff same (canonicalPathPieces_mem.mp left) (canonicalPathPieces_mem.mp right)
  have kept := eraseOppositeWidthConflicts_halfFree free pieceSimple
    (block_parent_mono (fun i => (canonical i).toFinset) L) (fun {_ _ _} => lift)
    (fun {_ _ _} => apart) ∅ (fun {_ _} edge => (no_oppositeWidthConflict_canonicalPathPieces paths simple complete L edge).elim)
  have equal : erasePieceIncidences pieces ∅=pieces := by
    funext i
    simp [erasePieceIncidences]
  change HalfBridgeFree (Before pieces) 5
  rw [← equal]
  exact kept

/-- The ordinary quadratic row trim for dense inputs retains at least
29M/31 after orienting cuts canonically. The block lengths are unchanged. -/
theorem trimCanonicalPathPieces_at_original_width {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (hp : 0<p) (dense : 8*p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let L := 4*M/p
    ∃ B : Finset (CanonicalPathBlockIndex paths L), B.card≤p ∧
      29*M≤31*(∑ i∈ B, (canonicalPathPieces paths L i).length) := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let canonical := fun i => widthCanonicalRow (paths i)
  have converted : (∑ i, (canonical i).length)=M := by simp [canonical,M]
  have dense' : 8*p≤∑ i, (canonical i).length := by simpa only [converted] using dense
  have fitted := trimSplitListPaths_at_original_width canonical
    (fun i => widthCanonicalRow_simple (simple i)) hp dense'
  rw [converted] at fitted
  obtain ⟨B,budget,cost⟩ := fitted
  have count : (∑ i ∈ univ \ B, (splitListPaths canonical L i).length)
      +(∑ i∈B, (splitListPaths canonical L i).length)=M := by
    rw [sum_sdiff (subset_univ B),splitListPaths_size canonical (fun i => widthCanonicalRow_simple (simple i)),converted]
  change 31*(∑ i ∈ univ \ B, (splitListPaths canonical L i).length)≤2*M at cost
  refine ⟨B,budget,?_⟩
  simp only [canonicalPathPieces_length]
  change 29*M≤31*(∑ i∈B, (splitListPaths canonical L i).length)
  omega

end OnlineReachabilityPreservers
