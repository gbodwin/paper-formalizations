import Mathlib.Data.Finset.Sort
import OnlineReachabilityPreservers.HalfFiveReorderedPathCuts
import OnlineReachabilityPreservers.HalfFiveReverseClassCleaning

/-! The original-average cleaning conclusion for simple half-five-free
inputs with at most one opposite partner per row. Partners can share only
part of either row. The shared labels determine aligned path cuts, and
the pieces belonging to each retained pair share their vertex copies. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Put the shared labels first, in the same order on both sides of a pair.
The remaining labels fill any free positions without breaking alignment. -/
def pairedWidthRow {V : Type*} [LinearOrder V] (row mate : List V) : List V :=
  (row.toFinset ∩ mate.toFinset).sort ++ (row.toFinset \ mate.toFinset).sort

@[simp] theorem pairedWidthRow_mem {V : Type*} [LinearOrder V] (row mate : List V) (x : V) :
    x ∈ pairedWidthRow row mate ↔ x ∈ row := by
  by_cases on : x ∈ mate <;> simp [pairedWidthRow, on]

theorem pairedWidthRow_simple {V : Type*} [LinearOrder V] (row mate : List V) :
    (pairedWidthRow row mate).Nodup := by
  refine List.Nodup.append (sort_nodup _ _) (sort_nodup _ _) ?_
  intro x shared exclusive
  rw [mem_sort, mem_inter] at shared
  rw [mem_sort, mem_sdiff] at exclusive
  exact exclusive.2 shared.2

theorem pairedWidthRow_perm {V : Type*} [LinearOrder V] {row mate : List V}
    (simple : row.Nodup) : (pairedWidthRow row mate).Perm row :=
  (List.perm_ext_iff_of_nodup (pairedWidthRow_simple row mate) simple).mpr
    (pairedWidthRow_mem row mate)

@[simp] theorem pairedWidthRow_length {V : Type*} [LinearOrder V] {row mate : List V}
    (simple : row.Nodup) : (pairedWidthRow row mate).length = row.length :=
  (pairedWidthRow_perm simple).length_eq

theorem pairedWidthRow_idxOf_eq {V : Type*} [LinearOrder V] {row mate : List V}
    {x : V} (left : x ∈ row) (right : x ∈ mate) :
    (pairedWidthRow row mate).idxOf x = (pairedWidthRow mate row).idxOf x := by
  have present : x ∈ (row.toFinset ∩ mate.toFinset).sort := by simp [left, right]
  have present' : x ∈ (mate.toFinset ∩ row.toFinset).sort := by simp [left, right]
  unfold pairedWidthRow
  rw [List.idxOf_append_of_mem present, List.idxOf_append_of_mem present', inter_comm]


/-- All opposite comparisons of a row use its designated partner. -/
def MatchedOppositeComparisons {I V : Type*} [DecidableEq V] (paths : I → List V)
    (partner : I → I) : Prop :=
  ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → partner i = j

theorem alignedOppositeRanks_of_matched {I V : Type*} [LinearOrder V]
    (paths : I → List V) (partner : I → I) (matched : MatchedOppositeComparisons paths partner) :
    AlignedOppositeRanks paths (fun i => pairedWidthRow (paths i) (paths (partner i))) := by
  intro i j x y forward backward
  have first := matched forward backward
  have second := matched backward forward
  simp only [first, second]
  exact ⟨pairedWidthRow_idxOf_eq forward.1 backward.2.1,
    pairedWidthRow_idxOf_eq forward.2.1 backward.1⟩

/-- There is at most one row that makes an opposite comparison to a fixed row. -/
def UniqueOppositePartners {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ ⦃i j k x y u v⦄, Before paths i x y → Before paths j y x →
    Before paths i u v → Before paths k v u → j = k

/-- After aligned cutting, any two opposite partners of the same block
have both the same original row and the same block index. -/
theorem reorderedPathPieces_uniqueOppositePartners {n p : ℕ} (paths order : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (perm : ∀ i, (order i).Perm (paths i))
    (aligned : AlignedOppositeRanks paths order) (unique : UniqueOppositePartners paths)
    (L : ℕ) : UniqueOppositePartners (reorderedPathPieces paths order L) := by
  let pieces := reorderedPathPieces paths order L
  intro i j k x y u v first second third fourth
  have lift {b x y} (step : Before pieces b x y) : Before paths b.fst x y :=
    listBefore_of_sublist (paths := fun b : ListBlockIndex order L => paths b.fst)
      (simple b.fst) (reorderedPathPieces_sublist paths order L b) step
  have block {b : ListBlockIndex order L} {x : Fin n} (on : x ∈ pieces b) :
      (order b.fst).idxOf x / L = b.snd.val :=
    (mem_localPathBlock.mp ((reorderedPathPieces_mem perm).mp on)).2
  have sameParent := unique (lift first) (lift second) (lift third) (lift fourth)
  have alignLeft := (aligned (lift first) (lift second)).1
  have alignRight := (aligned (lift third) (lift fourth)).1
  have firstBlock := block first.1
  have secondBlock := block second.2.1
  have thirdBlock := block third.1
  have fourthBlock := block fourth.2.1
  rw [← alignLeft, firstBlock] at secondBlock
  rw [← alignRight, thirdBlock] at fourthBlock
  exact reorderedPathBlock_eq sameParent (secondBlock.symm.trans fourthBlock)


/-- Two rows contain the same pair of vertices in opposite order. -/
def OppositeComparison {I V : Type*} [DecidableEq V] (paths : I → List V) (i j : I) : Prop :=
  ∃ x y, Before paths i x y ∧ Before paths j y x

theorem OppositeComparison.symm {I V : Type*} [DecidableEq V] {paths : I → List V} {i j : I}
    (h : OppositeComparison paths i j) : OppositeComparison paths j i := by
  obtain ⟨x, y, forward, backward⟩ := h
  exact ⟨y, x, backward, forward⟩

/-- Pair opposite rows and fix a row with no opposite comparison. -/
noncomputable def oppositeComparisonPartner {I V : Type*} [DecidableEq V]
    (paths : I → List V) (i : I) : I := by
  classical
  exact if paired : ∃ j, OppositeComparison paths i j then paired.choose else i

theorem oppositeComparisonPartner_eq {I V : Type*} [DecidableEq V]
    {paths : I → List V} (unique : UniqueOppositePartners paths) {i j : I}
    (opposite : OppositeComparison paths i j) : oppositeComparisonPartner paths i = j := by
  classical
  have found : ∃ k, OppositeComparison paths i k := ⟨j, opposite⟩
  obtain ⟨x, y, forward, backward⟩ := found.choose_spec
  obtain ⟨u, v, otherForward, otherBackward⟩ := opposite
  unfold oppositeComparisonPartner
  rw [dite_eq_left found]
  exact unique forward backward otherForward otherBackward

theorem oppositeComparisonPartner_involutive {I V : Type*} [DecidableEq V]
    {paths : I → List V} (unique : UniqueOppositePartners paths) :
    Function.Involutive (oppositeComparisonPartner paths) := by
  classical
  intro i
  by_cases found : ∃ j, OppositeComparison paths i j
  · obtain ⟨j, opposite⟩ := found
    rw [oppositeComparisonPartner_eq unique opposite, oppositeComparisonPartner_eq unique opposite.symm]
  · have same : oppositeComparisonPartner paths i = i := by
      simp only [oppositeComparisonPartner, dite_eq_right found]
    rw [same, same]

/-- Choose the earlier member as the common group of an opposite pair. -/
noncomputable def oppositeComparisonGroup {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (i : I) : I := min i (oppositeComparisonPartner paths i)

theorem oppositeComparisonGroup_eq {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} (unique : UniqueOppositePartners paths) {i j : I}
    (opposite : OppositeComparison paths i j) : oppositeComparisonGroup paths i =
      oppositeComparisonGroup paths j := by
  simp only [oppositeComparisonGroup, oppositeComparisonPartner_eq unique opposite,
    oppositeComparisonPartner_eq unique opposite.symm, min_comm]

theorem oppositeComparisonGroup_fiber_le_two {I V : Type*} [Fintype I] [LinearOrder I]
    [DecidableEq V] {paths : I → List V} (unique : UniqueOppositePartners paths) (g : I) :
    ((univ : Finset I).filter (fun i => oppositeComparisonGroup paths i = g)).card ≤ 2 := by
  let mate := oppositeComparisonPartner paths
  have sub : ((univ : Finset I).filter (fun i => oppositeComparisonGroup paths i = g)) ⊆
      {g, mate g} := by
    intro i on
    have tie := (mem_filter.mp on).2
    change min i (mate i) = g at tie
    rcases min_cases i (mate i) with first | second
    · exact mem_insert.mpr (Or.inl (first.1.symm.trans tie))
    · have same : mate i = g := second.1.symm.trans tie
      have same' : i = mate g :=
        (oppositeComparisonPartner_involutive unique i).symm.trans (congrArg mate same)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr same'))
  exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))


/-- The half-five original-average conclusion of Lemma 23 holds for
simple inputs in which the opposite-comparison graph is a matching.
Partners may have different sets of private vertices. -/
theorem regularization_list_frozen_half_five_of_unique_opposite_partners {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (unique : UniqueOppositePartners paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  by_cases many : 8 * max n p ≤ M
  · let mate := oppositeComparisonPartner paths
    let order (i : Fin p) := pairedWidthRow (paths i) (paths (mate i))
    have perm (i : Fin p) : (order i).Perm (paths i) := pairedWidthRow_perm (simple i)
    have aligned : AlignedOppositeRanks paths order :=
      alignedOppositeRanks_of_matched paths mate (fun {_ _ _ _} forward backward =>
        oppositeComparisonPartner_eq unique ⟨_, _, forward, backward⟩)
    have pDense : 8 * p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans many
    obtain ⟨B, pathsFit, enough⟩ :=
      trimReorderedPathPieces_at_original_width paths order simple perm hp pDense
    let raw := reorderedPathPieces paths order L
    let pieces (i : B) := raw i.val
    have pieceSimple (i : B) : (pieces i).Nodup :=
      (reorderedPathPieces_sublist paths order L i.val).nodup (simple i.val.fst)
    have piecesFree : HalfBridgeFree (Before pieces) 5 := by
      intro d cutoff bridge earlier
      exact reorderedPathPieces_halfFive paths order simple perm free aligned L cutoff
        (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)) earlier
    have allUnique := reorderedPathPieces_uniqueOppositePartners paths order simple perm aligned unique L
    have piecesUnique : UniqueOppositePartners pieces := by
      intro i j k x y u v first second third fourth
      exact Subtype.ext (allUnique (i := i.val) (j := j.val) (k := k.val) first second third fourth)
    have count : (∑ i : B, (pieces i).length) = ∑ i ∈ B, (raw i).length :=
      sum_attach B (fun i => (raw i).length)
    have orderSimple (i : Fin p) : (order i).Nodup := (perm i).symm.nodup (simple i)
    have width (i : B) : (pieces i).length ≤ L := by
      change (raw i.val).length ≤ L
      rw [reorderedPathPieces_length perm L i.val]
      exact localPathBlock_length _ (orderSimple i.val.fst) (four_average_width hp long).1 _
    have total : (∑ i : B, (pieces i).length) ≤ M := by
      rw [count]
      calc
        _ ≤ ∑ i, (raw i).length := sum_le_sum_of_subset (subset_univ B)
        _ = ∑ i, (order i).length := by
          simp only [raw, reorderedPathPieces_length perm, splitListPaths_size order orderSimple]
        _ = M := sum_congr rfl (fun i _ => (perm i).length_eq)
    refine regularization_list_frozen_half_five_of_grouped_rows pieces pieceSimple piecesFree
      (oppositeComparisonGroup pieces)
      (fun {_ _ _ _} forward backward => oppositeComparisonGroup_eq piecesUnique
        ⟨_, _, forward, backward⟩)
      (oppositeComparisonGroup_fiber_le_two piecesUnique)
      hn hp dense long ((Fintype.card_coe B).le.trans pathsFit) width ?_ total
    rwa [count]
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,lower,upper,caps⟩

/-- A distinct nonempty witness satisfying the same frozen caps and retaining
one eighth of the mass for the unique-opposite-partner class. -/
theorem regularization_literal_frozen_half_five_of_unique_opposite_partners {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (unique : UniqueOppositePartners paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_unique_opposite_partners
        paths (fun i => (valid i).2) free unique hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
