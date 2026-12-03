import Mathlib.Data.List.Lex
import OnlineReachabilityPreservers.HalfFiveReorderedPathCuts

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

/-- In this class, each oppositely ordered common comparison comes
from two complete reverse rows. -/
def CompleteReverseComparisons {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → paths j=(paths i).reverse

theorem widthCanonicalRow_perm {V : Type*} [LinearOrder V] (row : List V) :
    (widthCanonicalRow row).Perm row := by
  rcases widthCanonicalRow_eq_or_reverse row with h | h
  · rw [h]
  · rw [h]
    exact List.reverse_perm row

private theorem widthCanonicalRow_aligned {I V : Type*} [LinearOrder V] (paths : I → List V)
    (complete : CompleteReverseComparisons paths) :
    AlignedOppositeRanks paths (fun i => widthCanonicalRow (paths i)) := by
  intro i j x y forward backward
  have same : widthCanonicalRow (paths j) = widthCanonicalRow (paths i) := by
    rw [complete forward backward, widthCanonicalRow_reverse]
  exact ⟨congrArg (List.idxOf x) same.symm, congrArg (List.idxOf y) same.symm⟩

/-- Complete reverse comparisons cannot straddle just one of the two cuts. -/
theorem no_oppositeWidthConflict_canonicalPathPieces {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (complete : CompleteReverseComparisons paths) (L : ℕ)
    {a b : CanonicalPathBlockIndex paths L × Fin n} :
    ¬ OppositeWidthConflict paths (canonicalPathPieces paths L) Sigma.fst a b :=
  no_oppositeWidthConflict_reorderedPathPieces paths (fun i => widthCanonicalRow (paths i)) simple
    (fun i => widthCanonicalRow_perm (paths i)) (widthCanonicalRow_aligned paths complete) L

/-- For complete reverse comparisons, the aligned split preserves
half-five exclusion without any deletion for the path cuts. -/
theorem canonicalPathPieces_halfFive {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (complete : CompleteReverseComparisons paths) (L : ℕ) :
    HalfBridgeFree (Before (canonicalPathPieces paths L)) 5 :=
  reorderedPathPieces_halfFive paths (fun i => widthCanonicalRow (paths i)) simple
    (fun i => widthCanonicalRow_perm (paths i)) free (widthCanonicalRow_aligned paths complete) L

/-- The ordinary quadratic row trim for dense inputs retains at least
29M/31 after orienting cuts canonically. The block lengths are unchanged. -/
theorem trimCanonicalPathPieces_at_original_width {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (hp : 0<p) (dense : 8*p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let L := 4*M/p
    ∃ B : Finset (CanonicalPathBlockIndex paths L), B.card≤p ∧
      29*M≤31*(∑ i∈ B, (canonicalPathPieces paths L i).length) :=
  trimReorderedPathPieces_at_original_width paths (fun i => widthCanonicalRow (paths i)) simple
    (fun i => widthCanonicalRow_perm (paths i)) hp dense

end OnlineReachabilityPreservers
