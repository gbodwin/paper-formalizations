import OnlineReachabilityPreservers.FrozenClippingMarginAudit

/-! The two sequential clipping orders can give different half-mass certificates. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- Reverse both the arrivals and the local orders in the literal
half-mass example. The long row now arrives last and starts at zero. -/
def literalClippingReversedRows (i : Fin 15) : List (Fin 60) :=
  (literalClippingEqualityRows i.rev).reverse

set_option maxRecDepth 20000 in
theorem literalClippingReversedRows_valid :
    Function.Injective literalClippingReversedRows ∧
    ∀ i, (literalClippingReversedRows i).Nodup ∧ literalClippingReversedRows i ≠ [] := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem literalClippingReversedRows_shared (i j : Fin 15) (x : Fin 60) :
    i ≠ j → x ∈ literalClippingReversedRows i → x ∈ literalClippingReversedRows j → x = 0 := by
  revert i j x
  decide +kernel

theorem literalClippingReversedRows_fullFree (k : ℕ) :
    BridgeFree (BeforeIn literalClippingReversedRows) k := by
  intro d _
  constructor
  intro b
  let last := Fin.last d
  have atStart : b.vertex 0 = 0 :=
    literalClippingReversedRows_shared _ _ _ (b.river_ne_arc 0) b.riverStep.1 (b.arcStep 0).1
  have atEnd : b.vertex (Fin.last (d+1)) = 0 :=
    literalClippingReversedRows_shared _ _ _ (b.river_ne_arc last) b.riverStep.2.1 (b.arcStep last).2.1
  have same := congrArg Fin.val (b.distinctVertices (atStart.trans atEnd.symm))
  change 0 = d+1 at same
  omega

private theorem literal_clipping_filter
    (rows : Fin 15 → List (Fin 60)) (common : ∀ i, 0 ∈ rows i)
    (unique : ∀ i j v, v ≠ 0 → v ∈ rows i → v ∈ rows j → i = j) :
    clipListDegrees rows 4 = fun i => (rows i).filter fun v => decide (v ≠ 0 ∨ i.val < 4) := by
  funext i
  unfold clipListDegrees
  apply List.filter_congr
  intro v on
  change decide (i ∈ (((occurrences (fun j => (rows j).toFinset) v).sort (· ≤ ·)).take 4).toFinset) =
    decide (v ≠ 0 ∨ i.val < 4)
  by_cases isZero : v = 0
  · subst v
    have all : occurrences (fun j => (rows j).toFinset) (0 : Fin 60) = univ := by
      ext j
      simp only [mem_occurrences,List.mem_toFinset,common,mem_univ]
    rw [all,Fin.sort_univ]
    simp only [List.mem_toFinset,List.mem_take_iff_idxOf_lt (List.mem_finRange _),List.idxOf_finRange,
      ne_self_iff_false,false_or]
  · have just : occurrences (fun j => (rows j).toFinset) v = {i} := by
      ext j
      simp only [mem_occurrences,List.mem_toFinset,mem_singleton]
      exact ⟨fun seen => (unique _ _ _ isZero on seen).symm,fun same => same.symm ▸ on⟩
    rw [just,Finset.sort_singleton]
    simp [isZero]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2500000 in
/-- In the original literal example row-first clipping keeps half
the incidences. In its reversal, degree-first clipping does. -/
theorem literal_clipping_orders_separate :
    let rows := literalClippingEqualityRows
    let reversed := literalClippingReversedRows
    let M := ∑ i, (rows i).length
    let L := 4 * M / 15
    let D := 4 * M / 60
    M = 74 ∧ (∑ i, (reversed i).length) = M ∧
    2 * (listLengthExcess rows L + listDegreeExcess (fun i => (rows i).take L) D) = M ∧
    M < 2 * (listDegreeExcess rows D + listLengthExcess (clipListDegrees rows D) L) ∧
    2 * (listDegreeExcess reversed D + listLengthExcess (clipListDegrees reversed D) L) = M ∧
    M < 2 * (listLengthExcess reversed L + listDegreeExcess (fun i => (reversed i).take L) D) := by
  have originalClip := literal_clipping_filter literalClippingEqualityRows
    (by decide +kernel) (by decide +kernel)
  have reversedClip := literal_clipping_filter literalClippingReversedRows
    (by decide +kernel) (by decide +kernel)
  have widths : 4 * (∑ i, (literalClippingEqualityRows i).length) / 60 = 4 := by decide +kernel
  dsimp only
  rw [widths, originalClip, reversedClip]
  decide +kernel

end OnlineReachabilityPreservers.SourceAudit
