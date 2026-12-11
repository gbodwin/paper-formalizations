import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.HalfSixTerminalBlockTest

/-! Repair terminal returns across degree-copy boundaries using the
arrival ranks of the two occurrences. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

/-- Rank an occurrence of a label among its original incident rows. -/
noncomputable def degreeOccurrenceRank (rows : I → List V) (i : I) (x : V) : ℕ :=
  (predecessors (occurrences (fun j => (rows j).toFinset) x) i).card

omit [Fintype V] in
private theorem degreeOccurrenceRank_of_copy {rows : I → List V} {width : ℕ} {i : I}
    {v : ListVertexBlockIndex rows width} (on : v ∈ splitListVertices rows width i) :
    v.fst ∈ rows i ∧ degreeOccurrenceRank rows i v.fst / width = v.snd.val := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
  exact ⟨x.property,rfl⟩

/-- Erase the first `span` occurrences in each noninitial copy of
an original label. -/
noncomputable def degreeRankBandIncidences (rows : I → List V) (width span : ℕ) :
    Finset (I × ListVertexBlockIndex rows width) :=
  (pieceIncidences (splitListVertices rows width) univ).filter fun a =>
    0 < a.2.snd.val ∧ degreeOccurrenceRank rows a.1 a.2.fst % width < span

private theorem degreeRankBand_excludes_near_pair {rows : I → List V} {width span : ℕ}
    (widthPos : 0 < width) {i j : I} {x y : ListVertexBlockIndex rows width}
    (same : x.fst = y.fst) (different : x ≠ y)
    (first : x ∈ erasePieceIncidences (splitListVertices rows width) (degreeRankBandIncidences rows width span) i)
    (last : y ∈ erasePieceIncidences (splitListVertices rows width) (degreeRankBandIncidences rows width span) j)
    (order : degreeOccurrenceRank rows i x.fst ≤ degreeOccurrenceRank rows j y.fst)
    (near : degreeOccurrenceRank rows j y.fst ≤ degreeOccurrenceRank rows i x.fst + span) : False := by
  obtain ⟨oldFirst,_⟩ := mem_erasePieceIncidences.mp first
  obtain ⟨oldLast,present⟩ := mem_erasePieceIncidences.mp last
  have dx := (degreeOccurrenceRank_of_copy oldFirst).2
  have dy := (degreeOccurrenceRank_of_copy oldLast).2
  have distinctBlocks : x.snd.val ≠ y.snd.val := by
    rcases x with ⟨x,q⟩
    rcases y with ⟨y,r⟩
    change x = y at same
    subst y
    exact fun eq => different (congrArg (Sigma.mk x) (Fin.ext eq))
  have separate : degreeOccurrenceRank rows i x.fst / width < degreeOccurrenceRank rows j y.fst / width :=
    (Nat.div_le_div_right order).lt_of_ne (fun eq => distinctBlocks (dx.symm.trans (eq.trans dy)))
  have reachesCut := (Nat.div_lt_iff_lt_mul widthPos).mp separate
  have decomp := Nat.mod_add_div (degreeOccurrenceRank rows j y.fst) width
  have offset : degreeOccurrenceRank rows j y.fst % width < span := by
    rw [Nat.mul_comm] at reachesCut
    omega
  exact present (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,oldLast⟩,
    dy ▸ (Nat.zero_le _ |>.trans_lt separate),offset⟩)

/-- A bounded return between distinct copies has nearby first and last
occurrences in the original label's arrival order. -/
def ShortCopiedReturnDegreeSpanLE (rows : I → List V) (width radius span : ℕ) : Prop :=
  ∀ {d : ℕ} (v : Fin (d+2) → ListVertexBlockIndex rows width) (a : Fin (d+1) → I),
    d+1 ≤ radius →
    (∀ t, Before (splitListVertices rows width) (a t) (v t.castSucc) (v t.succ)) →
    (v 0).fst = (v (Fin.last (d+1))).fst → v 0 ≠ v (Fin.last (d+1)) →
    let x := degreeOccurrenceRank rows (a 0) (v 0).fst
    let y := degreeOccurrenceRank rows (a (Fin.last d)) (v (Fin.last (d+1))).fst
    max x y ≤ min x y + span

/-- The occurrence bands remove a terminal copy of any short return
whose two end occurrences satisfy the rank span test. -/
theorem noShortSplitReturn_erase_degreeRankBands
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) {width radius span : ℕ}
    (widthPos : 0 < width) (bound : ShortCopiedReturnDegreeSpanLE rows width radius span) :
    NoShortSplitReturn (erasePieceIncidences (splitListVertices rows width)
      (degreeRankBandIncidences rows width span)) (·.fst) radius := by
  let copies := splitListVertices rows width
  let bands := degreeRankBandIncidences rows width span
  let kept := erasePieceIncidences copies bands
  intro d v a short along same
  cases d with
  | zero => congr 1
  | succ d =>
    by_contra different
    have lift {i x y} (step : Before kept i x y) : Before copies i x y :=
      listBefore_of_sublist (splitListVertices_simple rows width i (simple i))
        (erasePieceIncidences_sublist copies bands i) step
    have first : v 0 ∈ kept (a 0) := (along 0).1
    have last : v (Fin.last (d+1)) ∈ kept (a (Fin.last d)) := by
      simpa only [Fin.succ_last] using (along (Fin.last d)).2.1
    have fit := bound v a short (fun t => lift (along t)) same different
    dsimp only at fit
    rcases le_total (degreeOccurrenceRank rows (a 0) (v 0).fst)
      (degreeOccurrenceRank rows (a (Fin.last d)) (v (Fin.last (d+1))).fst) with order | order
    · exact degreeRankBand_excludes_near_pair widthPos same different first last order
        (by simpa only [max_eq_right order,min_eq_left order] using fit)
    · exact degreeRankBand_excludes_near_pair widthPos same.symm (fun eq => different eq.symm) last first order
        (by simpa only [max_eq_left order,min_eq_right order] using fit)

/-- The half-bridge cutoff is unchanged after width copying and erasing
bands that break the tested terminal returns. -/
theorem halfBridgeFree_erase_degreeRankBands
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) {width k span : ℕ}
    (widthPos : 0 < width) (free : HalfBridgeFree (Before rows) k)
    (bound : ShortCopiedReturnDegreeSpanLE rows width (k-3) span) :
    HalfBridgeFree (Before (erasePieceIncidences (splitListVertices rows width)
      (degreeRankBandIncidences rows width span))) k := by
  let copies := splitListVertices rows width
  let bands := degreeRankBandIncidences rows width span
  apply free.split_list_vertices_of_noShortSplitReturn (·.fst) _
    (noShortSplitReturn_erase_degreeRankBands simple widthPos bound)
  intro i x y step
  exact splitListVertices_step (simple i)
    (listBefore_of_sublist (splitListVertices_simple rows width i (simple i))
      (erasePieceIncidences_sublist copies bands i) step)

/-- Charge each erased occurrence to the original label, the preceding
copy boundary, and its offset. -/
theorem degreeRankBandIncidences_card (rows : I → List V) (width span : ℕ) :
    (degreeRankBandIncidences rows width span).card ≤
      ∑ x, ((occurrences (fun i => (rows i).toFinset) x).card / width)*span := by
  let bands := degreeRankBandIncidences rows width span
  let hits (v : V) := occurrences (fun i => (rows i).toFinset) v
  let rank (a : bands) := degreeOccurrenceRank rows a.val.1 a.val.2.fst
  have data (a : bands) : a.val.2 ∈ splitListVertices rows width a.val.1 ∧
      0 < a.val.2.snd.val ∧ rank a % width < span := by
    obtain ⟨on,q,s⟩ := mem_filter.mp a.property
    exact ⟨(mem_pieceIncidences.mp on).2,q,s⟩
  have original (a : bands) : a.val.1 ∈ hits a.val.2.fst :=
    mem_occurrences.mpr (List.mem_toFinset.mpr (degreeOccurrenceRank_of_copy (data a).1).1)
  have quotient (a : bands) : rank a / width = a.val.2.snd.val :=
    (degreeOccurrenceRank_of_copy (data a).1).2
  let code (a : bands) : Σ v : V, Fin ((hits v).card / width) × Fin span :=
    ⟨a.val.2.fst,⟨a.val.2.snd.val-1,by
      have total : rank a ≤ (hits a.val.2.fst).card := card_le_card (filter_subset _ _)
      have cap : rank a / width ≤ (hits a.val.2.fst).card / width := Nat.div_le_div_right total
      rw [quotient] at cap
      have first := (data a).2.1
      omega⟩,⟨rank a % width,(data a).2.2⟩⟩
  have injective : Function.Injective code := by
    intro a b eq
    have sameLabel : a.val.2.fst = b.val.2.fst :=
      congrArg (fun (z : Σ v : V, Fin ((hits v).card / width) × Fin span) => z.fst) eq
    have prev : a.val.2.snd.val-1 = b.val.2.snd.val-1 := congrArg (fun z => z.snd.1.val) eq
    have offset : rank a % width = rank b % width := congrArg (fun z => z.snd.2.val) eq
    have sameBlock : a.val.2.snd.val = b.val.2.snd.val := by
      have ha := (data a).2.1
      have hb := (data b).2.1
      omega
    have sameQuot := (quotient a).trans (sameBlock.trans (quotient b).symm)
    have sameRank : rank a = rank b := by
      calc
        rank a = rank a % width + width * (rank a / width) := (Nat.mod_add_div _ _).symm
        _ = rank b % width + width * (rank b / width) := by rw [offset,sameQuot]
        _ = rank b := Nat.mod_add_div _ _
    have sameOwner : a.val.1 = b.val.1 := by
      by_contra different
      change (predecessors (hits a.val.2.fst) a.val.1).card =
        (predecessors (hits b.val.2.fst) b.val.1).card at sameRank
      rw [sameLabel] at sameRank
      rcases lt_or_gt_of_ne different with before | after
      · exact (predecessor_count_strict (sameLabel ▸ original a) before).ne sameRank
      · exact (predecessor_count_strict (original b) after).ne sameRank.symm
    have sameCopy : a.val.2 = b.val.2 := by
      apply Sigma.ext sameLabel
      exact (Fin.heq_ext_iff (congrArg (fun v => blockCount (hits v) width) sameLabel)).mpr sameBlock
    exact Subtype.ext (Prod.ext sameOwner sameCopy)
  simpa [bands,hits,Fintype.card_sigma,Fintype.card_prod] using Fintype.card_le_of_injective code injective

/-- The deleted mass is no more than the occurrence span times the mass
divided by the degree width. -/
theorem degreeRankBandIncidences_width_mul_card (rows : I → List V) (width span : ℕ) :
    width*(degreeRankBandIncidences rows width span).card ≤ span*(∑ i, (rows i).length) := by
  let hits (v : V) := occurrences (fun i => (rows i).toFinset) v
  calc
    _ ≤ width*(∑ x, ((hits x).card / width)*span) :=
      Nat.mul_le_mul_left _ (degreeRankBandIncidences_card rows width span)
    _ = ∑ x, width*(((hits x).card / width)*span) := Finset.mul_sum _ _ _
    _ ≤ ∑ x, span*(hits x).card := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ = span*(((hits x).card / width)*width) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = span*(∑ i, (rows i).toFinset.card) := by rw [← Finset.mul_sum, sum_occurrences]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => List.toFinset_card_le (rows i))

/-- In each surviving terminal pattern, at least one retained incidence
of the later copy is close in rank to an incidence of the older copy. -/
def SurvivingHalfSixTerminalRankSpanLE (rows : I → List V) (width span : ℕ) : Prop :=
  ∀ v (p : HalfSixTerminalPattern rows v), p.SurvivesVertexBlocks width →
    min (degreeOccurrenceRank rows (p.cycle 0) v) (degreeOccurrenceRank rows (p.triangle.arc 1) v) ≤
      max (degreeOccurrenceRank rows (p.cycle 2) v) (degreeOccurrenceRank rows p.triangle.river v) + span

/-- At half cutoff six, unique intersections allow the degree-band test
to focus on terminal patterns that survive the raw split. -/
theorem halfBridgeFree_six_erase_degreeRankBands_of_terminal_spans
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) {width span : ℕ}
    (widthPos : 0 < width) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (test : SurvivingHalfSixTerminalRankSpanLE rows width span) :
    HalfBridgeFree (Before (erasePieceIncidences (splitListVertices rows width)
      (degreeRankBandIncidences rows width span))) 6 := by
  let kept := erasePieceIncidences (splitListVertices rows width) (degreeRankBandIncidences rows width span)
  apply halfFree_six_of_no_retained_terminal_pattern simple free (fun {_ _ _ _} => unique)
    (kept := kept) (fun i => erasePieceIncidences_sublist _ _ i)
  intro v pattern survives earlier later earlierLabel laterLabel ranks earlierCycle laterCycle earlierRiver laterPrefix
  have distinct : earlier ≠ later := fun eq => ranks.ne (congrArg (fun x => x.snd.val) eq)
  have same := earlierLabel.trans laterLabel.symm
  have rankOrder {i j} (left : earlier ∈ kept i) (right : later ∈ kept j) :
      degreeOccurrenceRank rows i earlier.fst ≤ degreeOccurrenceRank rows j later.fst := by
    by_contra! reverse
    have nondecreasing := Nat.div_le_div_right (c := width) reverse.le
    rw [(degreeOccurrenceRank_of_copy (mem_erasePieceIncidences.mp right).1).2,
      (degreeOccurrenceRank_of_copy (mem_erasePieceIncidences.mp left).1).2] at nondecreasing
    exact ranks.not_ge nondecreasing
  have crossed {i j} (left : earlier ∈ kept i) (right : later ∈ kept j)
      (near : degreeOccurrenceRank rows j v ≤ degreeOccurrenceRank rows i v + span) : False :=
    degreeRankBand_excludes_near_pair widthPos same distinct left right (rankOrder left right)
      (by simpa only [earlierLabel, laterLabel] using near)
  have near := test v pattern survives
  rcases le_total (degreeOccurrenceRank rows (pattern.cycle 0) v)
      (degreeOccurrenceRank rows (pattern.triangle.arc 1) v) with late | late <;>
    rcases le_total (degreeOccurrenceRank rows (pattern.cycle 2) v)
      (degreeOccurrenceRank rows pattern.triangle.river v) with early | early
  · exact crossed earlierRiver laterCycle (by simpa only [min_eq_left late, max_eq_right early] using near)
  · exact crossed earlierCycle laterCycle (by simpa only [min_eq_left late, max_eq_left early] using near)
  · exact crossed earlierRiver laterPrefix (by simpa only [min_eq_right late, max_eq_right early] using near)
  · exact crossed earlierCycle laterPrefix (by simpa only [min_eq_right late, max_eq_left early] using near)

end OnlineReachabilityPreservers
