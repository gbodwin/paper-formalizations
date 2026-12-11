import OnlineReachabilityPreservers.FullReturnBoundaryCover
import OnlineReachabilityPreservers.HalfFiveOppositeOnlySplit

/-! Repair opposite comparisons crossing short rank intervals at the actual row cuts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

section RankBands

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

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
      (widthBoundaryIncidences rows width span)) := by
  let raw := splitListPaths rows width
  let bands := widthBoundaryIncidences rows width span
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
  have reverseY := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.1).1).2
  have reverseX := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.2.1).1).2
  have yWithin := spanBound forward (lift reverse) quotLt (reverseY.trans reverseX.symm)
  exact yKept (mem_widthBoundaryIncidences_of_parent_span rows positive separate.symm same.symm
    yRaw xRaw (by rw [← same]; exact forward) (by rw [← same]; exact yWithin))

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
  let bands := widthBoundaryIncidences copies L span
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
  have affordable : 16*bands.card ≤ M :=
    (widthBoundaryIncidences_scaled_mass copies
      (fun i => splitListVertices_simple rows D i (simple i)) spanLength).trans_eq copyMass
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
