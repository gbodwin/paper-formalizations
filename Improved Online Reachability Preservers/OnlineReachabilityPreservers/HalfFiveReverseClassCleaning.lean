import OnlineReachabilityPreservers.HalfFiveLocalVertexGroups
import OnlineReachabilityPreservers.HalfFiveCanonicalPathCuts
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-!
# Half-five cleaning for complete reversals

Align the width cuts of each reversed pair, then keep its surviving members
together when fitting the vertex budget. For simple half-five-free inputs
whose opposite comparisons always come from complete reversed rows, the
result meets the four original-average caps and retains at least one eighth
of the original mass.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

private theorem rowLength_ge_two_of_before {I V : Type*} [DecidableEq V]
    {paths : I → List V} {i : I} {x y : V} (step : Before paths i x y) :
    2≤(paths i).length := by
  have bound := List.idxOf_lt_length_of_mem step.2.1
  have earlier := step.2.2
  omega

private theorem rows_ne_of_parallel_long {I V : Type*} [LinearOrder I] [LinearOrder V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {i j : I} (large : 2≤(paths i).length) (same : paths i=paths j) : i=j := by
  by_contra different
  obtain ⟨x,y,tail,shape⟩ : ∃ x y tail, paths i=x::y::tail := by
    cases row : paths i with
    | nil => simp [row] at large
    | cons x rest =>
      cases rest with
      | nil => simp [row] at large
      | cons y tail => exact ⟨x,y,tail,rfl⟩
  have apart : x≠y := by
    have valid := simple i
    rw [shape,List.nodup_cons] at valid
    exact fun eq => valid.1 (by simp [eq])
  have one : Before paths i x y := by
    unfold SourceAudit.BeforeIn
    simp [shape,List.idxOf_cons_ne _ apart]
  have two : Before paths j x y := by
    unfold SourceAudit.BeforeIn at one ⊢
    rwa [← same]
  exact no_parallel_list_steps free (by decide) different one two

private theorem same_or_reverse_of_widthCanonical_eq {V : Type*} [LinearOrder V] {a b : List V}
    (same : widthCanonicalRow a=widthCanonicalRow b) : a=b ∨ a=b.reverse := by
  rcases widthCanonicalRow_eq_or_reverse a with ha | ha <;>
    rcases widthCanonicalRow_eq_or_reverse b with hb | hb
  · exact Or.inl (ha.symm.trans (same.trans hb))
  · exact Or.inr (ha.symm.trans (same.trans hb))
  · exact Or.inr (by simpa only [List.reverse_reverse] using congrArg List.reverse (ha.symm.trans (same.trans hb)))
  · exact Or.inl (by simpa only [List.reverse_reverse] using congrArg List.reverse (ha.symm.trans (same.trans hb)))

private def widthCanonicalClass {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) : Finset I :=
  univ.filter fun j => widthCanonicalRow (paths j)=widthCanonicalRow (paths i)

/-- Use the least parent of a nontrivial reversed class as its group
name. Short rows always have separate group names. -/
def reverseWidthGroup {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) : I :=
  if 2≤(paths i).length then (widthCanonicalClass paths i).min' (⟨i,by simp [widthCanonicalClass]⟩)
  else i

theorem reverseWidthGroup_canonical {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) :
    widthCanonicalRow (paths (reverseWidthGroup paths i))=widthCanonicalRow (paths i) := by
  unfold reverseWidthGroup
  split
  · have chosen : (widthCanonicalClass paths i).min' ⟨i,by simp [widthCanonicalClass]⟩
        ∈ widthCanonicalClass paths i := min'_mem _ _
    exact (mem_filter.mp chosen).2
  · rfl

theorem reverseWidthGroup_eq_of_opposite {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V)
    (complete : CompleteReverseComparisons paths) {i j : I} {x y : V}
    (first : Before paths i x y) (second : Before paths j y x) :
    reverseWidthGroup paths i=reverseWidthGroup paths j := by
  have same : widthCanonicalRow (paths j)=widthCanonicalRow (paths i) := by
    rw [complete first second,widthCanonicalRow_reverse]
  have firstLong := rowLength_ge_two_of_before first
  have secondLong := rowLength_ge_two_of_before second
  unfold reverseWidthGroup widthCanonicalClass
  rw [ite_eq_left firstLong,ite_eq_left secondLong]
  simp only [same]

private theorem reverseWidthGroup_parent_eq_or_opposite {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5) {i g : I}
    (member : reverseWidthGroup paths i=g) :
    i=g ∨ 2≤(paths i).length ∧ paths i=(paths g).reverse := by
  by_cases large : 2≤(paths i).length
  · have same : widthCanonicalRow (paths i)=widthCanonicalRow (paths g) := by
      rw [← member,reverseWidthGroup_canonical]
    rcases same_or_reverse_of_widthCanonical_eq same with eq | eq
    · exact Or.inl (rows_ne_of_parallel_long simple free large eq)
    · exact Or.inr ⟨large,eq⟩
  · exact Or.inl (by simpa [reverseWidthGroup,large] using member)

/-- Every representative has at most two rows. Nontrivial equal rows
are excluded by half-two-freeness, and short rows stay separate. -/
theorem reverseWidthGroup_fiber_le_two {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (g : I) :
    ((univ : Finset I).filter (fun i => reverseWidthGroup paths i=g)).card≤2 := by
  classical
  let fiber := (univ : Finset I).filter (fun i => reverseWidthGroup paths i=g)
  let key (i : I) := decide (i=g)
  have injective : Set.InjOn key fiber := by
    intro i ai j aj equal
    have hi := (mem_filter.mp ai).2
    have hj := (mem_filter.mp aj).2
    rcases reverseWidthGroup_parent_eq_or_opposite paths simple free hi with a | ⟨large,ai⟩
    · have b : j=g := by simpa [key,a,eq_comm] using equal
      exact a.trans b.symm
    · rcases reverseWidthGroup_parent_eq_or_opposite paths simple free hj with b | ⟨_,aj⟩
      · have old : i=g := by simpa [key,b] using equal
        exact old.trans b.symm
      · exact rows_ne_of_parallel_long simple free large (ai.trans aj.symm)
  exact (card_le_card_of_injOn key (fun _ _ => mem_univ _) injective).trans_eq (by decide : (univ : Finset Bool).card=2)

/-- A group occupies a vertex when any one of its rows does. -/
noncomputable def widthGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    (paths : I → List V) (group : I → I) (g : I) : Finset V :=
  widthLocalGroupMarks paths (fun _ => group) g

theorem mem_widthGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    {paths : I → List V} {group : I → I} {g : I} {v : V} :
    v∈widthGroupMarks paths group g ↔ ∃ i, group i=g ∧ v∈paths i :=
  mem_widthLocalGroupMarks

abbrev GroupedWidthVertex {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) :=
  VertexBlockIndex (widthGroupMarks paths group) R

/-- Split the incident groups into consecutive blocks, then assign the
same copy to every row of a group at the vertex. -/
noncomputable def widthGroupedRows {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (i : I) :
    List (GroupedWidthVertex paths group R) :=
  widthLocallyGroupedRows paths (fun _ => group) R i

@[simp] theorem widthGroupedRows_project {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (i : I) :
    (widthGroupedRows paths group R i).map Sigma.fst=paths i :=
  widthLocallyGroupedRows_project paths (fun _ => group) R i

/-- A projected two-step return retains its end label whenever opposite
rows share a group. The groups need no monotonicity in arrival order. -/
theorem widthGroupedRows_halfFive {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (group : I → I) (R : ℕ)
    (together : ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → group i=group j) :
    HalfBridgeFree (Before (widthGroupedRows paths group R)) 5 :=
  widthLocallyGroupedRows_halfFive paths simple free (fun _ => group) R
    (fun {_ _ _ _} a b => together a b)

/-- The groups incident to a copied vertex are exactly the image of
its incident rows under the group map. -/
theorem widthGroupedRows_occurrences_image {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (v : GroupedWidthVertex paths group R) :
    (occurrences (fun i => (widthGroupedRows paths group R i).toFinset) v).image group =
      occurrences (splitVertices (widthGroupMarks paths group) R) v :=
  widthLocallyGroupedRows_occurrences_image paths (fun _ => group) R v

/-- If each group contains at most two rows, a full group block is
incident to at least R and at most 2R rows. -/
theorem widthGroupedRows_block_profile {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) {R : ℕ} (positive : 0<R)
    (small : ∀ g, ((univ : Finset I).filter (fun i => group i=g)).card≤2) :
    let sets := fun i => (widthGroupedRows paths group R i).toFinset
    (∀ v, (occurrences sets v).card≤2*R) ∧
    ∃ full : Finset (GroupedWidthVertex paths group R),
      (∀ v∈full, R≤(occurrences sets v).card) ∧ (univ \ full).card=Fintype.card V :=
  widthLocallyGroupedRows_block_profile paths (fun _ => group) positive (fun _ => small)

/-- Within the aligned split, opposite steps still come from complete
reverse rows, now restricted to the same block. -/
theorem canonicalPathPieces_completeReverseComparisons {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (complete : CompleteReverseComparisons paths) (L : ℕ) :
    CompleteReverseComparisons (canonicalPathPieces paths L) := by
  let pieces := canonicalPathPieces paths L
  intro i j x y forward backward
  have lift {b u v} (step : Before pieces b u v) : Before paths b.fst u v :=
    listBefore_of_sublist (paths := fun k : CanonicalPathBlockIndex paths L => paths k.fst)
      (simple b.fst) (canonicalPathPieces_sublist paths L b) step
  have reverseRow := complete (lift forward) (lift backward)
  have aligned : widthCanonicalRow (paths j.fst)=widthCanonicalRow (paths i.fst) := by
    rw [reverseRow,widthCanonicalRow_reverse]
  have onI := (mem_localPathBlock.mp (canonicalPathPieces_mem.mp forward.1)).2
  have onJ := (mem_localPathBlock.mp (canonicalPathPieces_mem.mp backward.2.1)).2
  have blockEq : i.snd.val=j.snd.val := by
    change (widthCanonicalRow (paths j.fst)).idxOf x/L=j.snd.val at onJ
    rw [aligned] at onJ
    exact onI.symm.trans onJ
  let test (v : Fin n) := decide ((widthCanonicalRow (paths i.fst)).idxOf v/L=i.snd.val)
  have testJ : (fun v : Fin n => decide ((widthCanonicalRow (paths j.fst)).idxOf v/L=j.snd.val))=test :=
    funext (fun v => by simp only [aligned,← blockEq,test])
  change ((paths j.fst).filter _)=((paths i.fst).filter test).reverse
  rw [testJ]
  exact (congrArg (fun row => row.filter test) reverseRow).trans List.filter_reverse

/-- A fitted path family with opposite comparisons confined to groups
of size at most two can be split at vertices and peeled within the original
budgets. The path widths and mass are measured against the original input. -/
theorem regularization_list_frozen_half_five_of_grouped_rows {I : Type*}
    [LinearOrder I] [Fintype I] {n p M : ℕ} (pieces : I → List (Fin n))
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : HalfBridgeFree (Before pieces) 5)
    (group : I → I)
    (together : ∀ ⦃i j x y⦄, Before pieces i x y → Before pieces j y x → group i = group j)
    (small : ∀ g, ((univ : Finset I).filter (fun i => group i = g)).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (enough : 29 * M ≤ 31 * ∑ i, (pieces i).length) (total : ∑ i, (pieces i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_locally_grouped_rows pieces pieceSimple piecesFree
    (fun _ => group) (fun {_ _ _ _} a b => together a b) (fun _ => small)
    hn hp dense long pathsFit width _ total
  omega

/-- The original-average factor-four caps hold at half cutoff five
when every opposite comparison comes from complete reverse rows.
The original budgets and at least one eighth of the mass are retained. -/
theorem regularization_list_frozen_half_five_of_complete_reversals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (complete : CompleteReverseComparisons paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases many : 8*max n p≤M
  · have pDense : 8*p≤M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans many
    obtain ⟨B,pathsFit,enough⟩ := trimCanonicalPathPieces_at_original_width paths simple hp pDense
    let pieces (i : B) := canonicalPathPieces paths L i.val
    have pieceSimple (i : B) : (pieces i).Nodup :=
      (canonicalPathPieces_sublist paths L i.val).nodup (simple i.val.fst)
    have piecesFree : HalfBridgeFree (Before pieces) 5 := by
      intro d cutoff b earlier
      exact canonicalPathPieces_halfFive paths simple free complete L cutoff
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)) earlier
    have piecesComplete : CompleteReverseComparisons pieces :=
      fun {_ _ _ _} x y => canonicalPathPieces_completeReverseComparisons paths simple complete L x y
    let group := reverseWidthGroup pieces
    have count : (∑ i : B, (pieces i).length) =
        ∑ i ∈ B, (canonicalPathPieces paths L i).length :=
      sum_attach B (fun i => (canonicalPathPieces paths L i).length)
    have width (i : B) : (pieces i).length ≤ L := by
      change (canonicalPathPieces paths L i.val).length ≤ L
      rw [canonicalPathPieces_length]
      exact localPathBlock_length _ (widthCanonicalRow_simple (simple i.val.fst))
        (four_average_width hp long).1 _
    have total : (∑ i : B, (pieces i).length) ≤ M := by
      rw [count]
      calc
        _ ≤ ∑ i, (canonicalPathPieces paths L i).length := sum_le_sum_of_subset (subset_univ B)
        _ = ∑ i, (widthCanonicalRow (paths i)).length := by
          simp only [canonicalPathPieces_length, splitListPaths_size
            (fun i => widthCanonicalRow (paths i)) (fun i => widthCanonicalRow_simple (simple i))]
        _ = M := by simp [M]
    refine regularization_list_frozen_half_five_of_grouped_rows pieces pieceSimple piecesFree group
      (fun {_ _ _ _} x y => reverseWidthGroup_eq_of_opposite pieces piecesComplete x y)
      (reverseWidthGroup_fiber_le_two pieces pieceSimple piecesFree)
      hn hp dense long ((Fintype.card_coe B).le.trans pathsFit) width ?_ total
    rwa [count]
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,lower,upper,caps⟩

/-- The complete-reversal cleaning also gives distinct nonempty rows
with the same original-average mass guarantee. -/
theorem regularization_literal_frozen_half_five_of_complete_reversals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (complete : CompleteReverseComparisons paths) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_complete_reversals
        paths (fun i => (valid i).2) free complete hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
