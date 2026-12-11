import OnlineReachabilityPreservers.HalfFiveOppositeOnlySplit

/-! Repair opposite comparisons crossing short rank intervals at the actual row cuts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

section RankBands

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

/-- The first `span` positions of each noninitial width block. -/
noncomputable def rightRankBandIncidences (rows : I → List V) (width span : ℕ) :
    Finset (ListBlockIndex rows width × V) :=
  (pieceIncidences (splitListPaths rows width) univ).filter fun a =>
    0 < a.1.snd.val ∧ (rows a.1.fst).idxOf a.2 % width < span

/-- If each original opposite comparison has short rank span, erase only
positions immediately to the right of the path cuts. The span premise
is needed only when the reverse comparison stays within one block. -/
theorem localOrderAdmissible_erase_rightRankBands
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    {half : Bool} {k width span : ℕ} (positive : 0 < width)
    (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (spanBound : ∀ {a b x y}, Before rows a x y → Before rows b y x →
      (rows a).idxOf x / width < (rows a).idxOf y / width →
      (rows b).idxOf y / width = (rows b).idxOf x / width →
      (rows a).idxOf y ≤ (rows a).idxOf x + span) :
    localOrderAdmissible half k (erasePieceIncidences (splitListPaths rows width)
      (rightRankBandIncidences rows width span)) := by
  let raw := splitListPaths rows width
  let bands := rightRankBandIncidences rows width span
  let kept := erasePieceIncidences raw bands
  have lift {j x y} (step : Before kept j x y) : Before rows j.fst x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex rows width => rows j.fst)
      (simple j.fst) ((erasePieceIncidences_sublist raw bands j).trans List.filter_sublist) step
  have apart {j t} (different : j ≠ t) (same : j.fst = t.fst) {v}
      (left : v ∈ kept j) (right : v ∈ kept t) : False :=
    splitListPaths_disjoint different same (mem_erasePieceIncidences.mp left).1
      (mem_erasePieceIncidences.mp right).1
  refine localOrderAdmissible_of_split_through_five_without_opposites_across_pieces
    (·.fst) (block_parent_mono (fun i => (rows i).toFinset) width)
    (fun {_ _ _} => lift) (fun {_ _} => apart) free small ?_
  intro a b c x y separate same left right forward reverse
  change a.fst = b.fst at same
  obtain ⟨xRaw,_⟩ := mem_erasePieceIncidences.mp left
  obtain ⟨yRaw,yKept⟩ := mem_erasePieceIncidences.mp right
  have xQuot : (rows a.fst).idxOf x / width = a.snd.val := (mem_localPathBlock.mp xRaw).2
  have yQuot : (rows a.fst).idxOf y / width = b.snd.val := same.symm ▸ (mem_localPathBlock.mp yRaw).2
  have neqQuot : (rows a.fst).idxOf x / width ≠ (rows a.fst).idxOf y / width := by
    intro eq
    apply separate
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    change i = j at same
    subst j
    have sameBlock : a = b := Fin.ext (xQuot.symm.trans (eq.trans yQuot))
    rw [sameBlock]
  have quotLt := (Nat.div_le_div_right forward.2.2.le).lt_of_ne neqQuot
  have xBeforeCut := (Nat.div_lt_iff_lt_mul positive).mp quotLt
  change (rows a.fst).idxOf x < ((rows a.fst).idxOf y / width) * width at xBeforeCut
  have reverseY := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.1).1).2
  have reverseX := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.2.1).1).2
  have yWithin := spanBound forward (lift reverse) quotLt (reverseY.trans reverseX.symm)
  change (rows a.fst).idxOf y ≤ (rows a.fst).idxOf x + span at yWithin
  have decomp := Nat.mod_add_div ((rows a.fst).idxOf y) width
  have rightSide : (rows a.fst).idxOf y % width < span := by
    rw [Nat.mul_comm] at xBeforeCut
    omega
  have noninitial : 0 < b.snd.val := yQuot ▸ (Nat.zero_le _ |>.trans_lt quotLt)
  apply yKept
  have atB : (rows b.fst).idxOf y % width < span := by rw [← same]; exact rightSide
  exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,yRaw⟩,noninitial,atB⟩

/-- Charge each deleted incidence to its parent row, the preceding cut,
and its offset to the right of that cut. -/
theorem rightRankBandIncidences_card (rows : I → List V) (width span : ℕ) :
    (rightRankBandIncidences rows width span).card ≤ ∑ i, ((rows i).length / width) * span := by
  let bands := rightRankBandIncidences rows width span
  let rank (a : ListBlockIndex rows width × V) := (rows a.1.fst).idxOf a.2
  have membership (a : bands) :
      a.val.2 ∈ splitListPaths rows width a.val.1 ∧
        0 < a.val.1.snd.val ∧ rank a.val % width < span := by
    obtain ⟨raw, q, s⟩ := mem_filter.mp a.property
    exact ⟨(mem_pieceIncidences.mp raw).2,q,s⟩
  have quotient (a : bands) : rank a.val / width = a.val.1.snd.val :=
    (mem_localPathBlock.mp (membership a).1).2
  let encode (a : bands) : Σ i : I, Fin ((rows i).length / width) × Fin span :=
    ⟨a.val.1.fst,⟨a.val.1.snd.val-1,by
      have present := (mem_localPathBlock.mp (membership a).1).1
      have bound : rank a.val / width ≤ (rows a.val.1.fst).length / width :=
        Nat.div_le_div_right (List.idxOf_lt_length_of_mem present).le
      rw [quotient a] at bound
      have positive := (membership a).2.1
      omega⟩,⟨rank a.val % width,(membership a).2.2⟩⟩
  have injective : Function.Injective encode := by
    intro a b equal
    have sameParent : a.val.1.fst = b.val.1.fst :=
      congrArg (fun (z : Σ i : I, Fin ((rows i).length / width) × Fin span) => z.fst) equal
    have predecessor : a.val.1.snd.val-1 = b.val.1.snd.val-1 :=
      congrArg (fun z => z.snd.1.val) equal
    have sameOffset : rank a.val % width = rank b.val % width :=
      congrArg (fun z => z.snd.2.val) equal
    have qa := (membership a).2.1
    have qb := (membership b).2.1
    have sameBlock : a.val.1.snd.val = b.val.1.snd.val := by omega
    have sameQuot := (quotient a).trans (sameBlock.trans (quotient b).symm)
    have rankEqual : rank a.val = rank b.val := by
      calc
        rank a.val = rank a.val % width + width * (rank a.val / width) := (Nat.mod_add_div _ _).symm
        _ = rank b.val % width + width * (rank b.val / width) := by rw [sameOffset,sameQuot]
        _ = rank b.val := Nat.mod_add_div _ _
    have sameLabel : a.val.2 = b.val.2 := by
      apply (List.idxOf_inj (mem_localPathBlock.mp (membership a).1).1).mp
      change (rows a.val.1.fst).idxOf a.val.2 = (rows b.val.1.fst).idxOf b.val.2 at rankEqual
      simpa only [← sameParent] using rankEqual
    have samePiece : a.val.1 = b.val.1 := by
      by_contra different
      exact splitListPaths_disjoint different sameParent (membership a).1
        (sameLabel.symm ▸ (membership b).1)
    exact Subtype.ext (Prod.ext samePiece sameLabel)
  simpa [bands,Fintype.card_sigma,Fintype.card_prod] using Fintype.card_le_of_injective encode injective

/-- The deletion cost scales with the span as a fraction of the block
width, even when the last blocks are incomplete. -/
theorem rightRankBandIncidences_width_mul_card (rows : I → List V) (width span : ℕ) :
    width * (rightRankBandIncidences rows width span).card ≤ span * (∑ i, (rows i).length) := by
  calc
    _ ≤ width * (∑ i, ((rows i).length / width) * span) :=
      Nat.mul_le_mul_left _ (rightRankBandIncidences_card rows width span)
    _ = ∑ i, width * (((rows i).length / width) * span) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, span * (rows i).length := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = span * (((rows i).length / width) * width) := by ring
        _ ≤ span * (rows i).length := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end RankBands

/-- A small rank span on crossed opposite comparisons allows cleaning
at the original averages by deleting at most one sixteenth of the
incidences near the cuts before fitting to the original budgets. -/
theorem regularization_list_frozen_through_five_of_small_crossed_rank_span
    {n p k span : ℕ} {half : Bool} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) (small : k ≤ 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (spanLength : 16*span ≤ 4*(∑ i, (rows i).length)/p)
    (halfSafe : half = true → NoShortSplitReturn
      (splitListVertices rows (4*(∑ i, (rows i).length)/n)) (·.fst) (k-3))
    (spanBound : let M := ∑ i, (rows i).length
      let copies := splitListVertices rows (4*M/n)
      let L := 4*M/p
      ∀ {a b x y}, Before copies a x y → Before copies b y x →
        (copies a).idxOf x / L < (copies a).idxOf y / L →
        (copies b).idxOf y / L = (copies b).idxOf x / L →
        (copies a).idxOf y ≤ (copies a).idxOf x + span) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 37*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  let raw := listRegularizedPaths rows D L
  let bands := rightRankBandIncidences copies L span
  let kept := erasePieceIncidences raw bands
  have widthD : 0 < D := (four_average_width hn dense).1
  have widthL : 0 < L := (four_average_width hp long).1
  have lifted {i x y} (step : Before copies i x y) : Before rows i x.fst y.fst :=
    splitListVertices_step (simple i) step
  have copyFree : localOrderAdmissible half k copies := by
    cases half
    · exact free.split_list_vertices_any (·.fst) (fun {_ _ _} => lifted)
    · exact free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => lifted) (halfSafe rfl)
  have keepFree : localOrderAdmissible half k kept :=
    localOrderAdmissible_erase_rightRankBands copies (fun i => splitListVertices_simple rows D i (simple i))
      widthL copyFree small (fun {_ _ _ _} => spanBound)
  have copyMass : (∑ i, (copies i).length) = M := by
    apply sum_congr rfl
    intro i _
    change (splitListVertices rows D i).length = (rows i).length
    rw [← splitListVertices_project rows D i, List.length_map]
  have bandCost : L * bands.card ≤ span * M :=
    (rightRankBandIncidences_width_mul_card copies L span).trans_eq (by rw [copyMass])
  have affordable : 16*bands.card ≤ M := by
    apply (Nat.mul_le_mul_left_iff widthL).mp
    calc
      _ = 16*(L * bands.card) := by ring
      _ ≤ 16*(span * M) := Nat.mul_le_mul_left _ bandCost
      _ = (16*span)*M := by ring
      _ ≤ L*M := Nat.mul_le_mul_right _ spanLength
  have rawSimple := listRegularizedPaths_simple rows simple D L
  have accounting := erasePieceIncidences_mass_add_loss rawSimple univ bands
  have rawMass := (regularization_list_mass_caps rows simple D L widthD widthL).1
  rw [rawMass] at accounting
  have erased : (pieceIncidences raw univ ∩ bands).card ≤ bands.card := card_le_card inter_subset_right
  have keptEnough : 8*(37+2)*M ≤ 9*37*(∑ i, (kept i).length) := by
    change (∑ i, (kept i).length) + (pieceIncidences raw univ ∩ bands).card = M at accounting
    omega
  exact regularization_list_frozen_after_width_sublists_of_mass rows simple
    (erasePieceIncidences_sublist raw bands) keepFree hn hp dense long le_rfl keptEnough

end OnlineReachabilityPreservers
