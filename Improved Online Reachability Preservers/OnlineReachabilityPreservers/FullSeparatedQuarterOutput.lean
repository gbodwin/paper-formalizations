import Mathlib.Algebra.Order.Floor.Div
import OnlineReachabilityPreservers.FullMarkedGroupedRowOrder
import OnlineReachabilityPreservers.ReverseIntersectionCopies
import OnlineReachabilityPreservers.SameSupportRowSelection

/-! Separate reverse intersections before charging copied-row repairs. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A ceiling degree width leaves room for two preliminary labels per
quarter vertex and the ordinary degree blocks within the original budget. -/
theorem doubledDegreeQuarterBinBudget {n m : ℕ} (positive : 0 < n) (massPos : 0 < m) :
    let D := (2*m) ⌈/⌉ n
    0 < D ∧ n/2+m/D ≤ n ∧ 2*D*(n/2+m/D) ≤ 4*m+n := by
  let D := (2*m) ⌈/⌉ n
  have fit : 2*m ≤ n*D := (ceilDiv_le_iff_le_mul positive).mp (by rfl)
  have dPos : 0 < D := by
    by_contra! no
    have zero : D = 0 := Nat.eq_zero_of_le_zero no
    rw [zero, mul_zero] at fit
    omega
  have tight : D*n ≤ 2*m+n-1 := by
    change ((2*m) ⌈/⌉ n)*n ≤ 2*m+n-1
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_mul_le_self _ _
  have block : (m/D)*D ≤ m := Nat.div_mul_le_self m D
  have twice : 2*(m/D)*D ≤ n*D := calc
    _ = 2*((m/D)*D) := by ring
    _ ≤ 2*m := Nat.mul_le_mul_left 2 block
    _ ≤ n*D := fit
  have remainder : 2*(m/D) ≤ n := Nat.le_of_mul_le_mul_right twice dPos
  have half : 2*(n/2) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n 2
  have initial : 2*D*(n/2) ≤ 2*m+n := calc
    _ = D*(2*(n/2)) := by ring
    _ ≤ D*n := Nat.mul_le_mul_left _ half
    _ ≤ 2*m+n := tight.trans (Nat.sub_le _ _)
  have paid : 2*D*(m/D) ≤ 2*m := calc
    _ = 2*((m/D)*D) := by ring
    _ ≤ 2*m := Nat.mul_le_mul_left 2 block
  change 0 < D ∧ n/2+m/D ≤ n ∧ 2*D*(n/2+m/D) ≤ 4*m+n
  refine ⟨dPos, by omega, ?_⟩
  rw [Nat.mul_add]
  omega

/-- First separate reverse intersections without erasing any incidences,
then use ordinary degree blocks with a ceiling width. -/
noncomputable def splitQuarterReverseThenDegrees {a b : ℕ}
    (paths : Fin b → List (Fin a)) (n : ℕ) (i : Fin b) :
    List (ListVertexBlockIndex (splitReverseIntersections paths) ((2*(∑ j, (paths j).length)) ⌈/⌉ n)) :=
  splitListVertices (splitReverseIntersections paths) ((2*(∑ j, (paths j).length)) ⌈/⌉ n) i

/-- The charge is measured on the graph after the two consecutive
vertex splits, at the length width set by the original quarter mass. -/
noncomputable def quarterSeparatedRowCharge {a b : ℕ}
    (paths : Fin b → List (Fin a)) (k n p : ℕ) : ℕ :=
  markedRowComponentOverflow (splitQuarterReverseThenDegrees paths n) k (2*(∑ i, (paths i).length)/p)

/-- The two vertex splits consume no mass, fit the original vertex
budget, and permit a full-bridge-preserving repair of the copied rows.
The quantitative loss accounts for the ceiling in the degree width. -/
theorem regularization_list_output_average_quarter_full_of_separated_row_charge {n p a b k : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (positive : 0 < ∑ i, (paths i).length) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 24*(∑ i, (clean i).length) + 16*quarterSeparatedRowCharge paths k n p + 3*n ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let m := ∑ i, (paths i).length
  let D := (2*m) ⌈/⌉ n
  let L := 2*m/p
  let colored := splitReverseIntersections paths
  let copied := splitQuarterReverseThenDegrees paths n
  let V := ListVertexBlockIndex colored D
  obtain ⟨dPos, vBudget, vLoss⟩ := doubledDegreeQuarterBinBudget hn positive
  have colorSimple (i) : (colored i).Nodup := splitReverseIntersections_simple simple i
  have colorAllowed : localOrderAdmissible false k colored :=
    splitReverseIntersections_fullFree simple allowed
  have colorMass : (∑ i, (colored i).length) = m :=
    sum_congr rfl (fun i _ => splitReverseIntersections_length paths i)
  have colorBound : Fintype.card (Fin a ×ₗ Bool) ≤ n/2 := by
    change Fintype.card (Fin a × Bool) ≤ n/2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have copiedMass : (∑ i, (copied i).length) = m := calc
    _ = ∑ i, (colored i).length := sum_congr rfl (fun i _ => splitListVertices_length colored D i)
    _ = m := colorMass
  have copiedSimple (i) : (copied i).Nodup := splitListVertices_simple colored D i (colorSimple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    colorAllowed.split_list_vertices_any (·.fst)
      (fun {i _ _} step => splitListVertices_step (colorSimple i) step)
  have degree (v : V) : (occurrences (fun i => (copied i).toFinset) v).card ≤ D := by
    change (occurrences (fun i => (splitListVertices colored D i).toFinset) v).card ≤ D
    simp only [splitListVertices_toFinset]
    exact splitVertices_degree _ dPos v
  have vCount : Fintype.card V ≤ n/2 + m/D := by
    have bound := (regularization_list_counts colored colorSimple (D := D) (L := 1) dPos (by decide)).1
    rw [colorMass] at bound
    exact bound.trans (Nat.add_le_add_right colorBound _)
  have vCharge : 2*D*Fintype.card V ≤ 4*m+n :=
    (Nat.mul_le_mul_left (2*D) vCount).trans vLoss
  obtain ⟨deleted, occupied, loss, room⟩ := exists_erase_marked_row_component_overflow copied k L
  let kept := erasePieceIncidences copied deleted
  have exactLoss := (erasePieceIncidences_mass_add_loss copiedSimple univ deleted).trans copiedMass
  rw [inter_eq_right.mpr occupied] at exactLoss
  have retained : m ≤ (∑ i, (kept i).length) + quarterSeparatedRowCharge paths k n p :=
    exactLoss.symm.trans_le (Nat.add_le_add_left loss _)
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, upper, caps⟩ :=
    regularization_list_output_average_quarter_full_after_degree_caps copied copiedSimple copiedAllowed
      hp indices (vCount.trans vBudget) copiedMass degree
      ⟨kept, fun i => erasePieceIncidences_sublist copied deleted i, retained, room⟩
  have charge : 6*D*Fintype.card V ≤ 12*m+3*n := by
    have eq : 6*D*Fintype.card V = 3*(2*D*Fintype.card V) := by ring
    omega
  change 13*m ≤ 24*(∑ i, (clean i).length) + 16*quarterSeparatedRowCharge paths k n p +
    6*D*Fintype.card V at keep
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, upper, caps⟩

/-- For full exclusion through size three or higher, the separated
incidence graph has no short cycle pairs through size five. -/
theorem splitQuarterReverseThenDegrees_no_short_pairs_five {a b k n : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (three : 3 ≤ k) :
    NoShortCyclePair (pathIncidenceGraph (splitQuarterReverseThenDegrees paths n)) 5 := by
  apply pathIncidenceGraph_no_short_pairs_five_of_unique_rows
  intro i j hi u v ui uj vi vj
  exact splitListVertices_unique (splitReverseIntersections_simple simple)
    (fun different xa xb ya yb => splitReverseIntersections_unique
      (BridgeFree.halfFree allowed) three different xa xb ya yb) hi ui uj vi vj

/-- At a cutoff from three through five, the charges that require a
pair of short cycles disappear after the preliminary separation. -/
theorem quarterSeparatedRowCharge_eq_zero_of_cutoff_le_five {a b k n p : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (three : 3 ≤ k) (five : k ≤ 5)
    (wide : 4 ≤ 2*(∑ i, (paths i).length)/p) :
    quarterSeparatedRowCharge paths k n p = 0 := by
  exact markedRowComponentOverflow_eq_zero_of_no_short_pairs _
    ((splitQuarterReverseThenDegrees_no_short_pairs_five (n := n) paths simple allowed three).mono five) wide

/-- With a small actual charge, both budgets and all four of the
output-average caps hold and at least one sixty-fourth survives. -/
theorem regularization_list_output_average_quarter_full_of_small_separated_row_charge {n p a b k : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (dense : 12*n ≤ ∑ i, (paths i).length)
    (small : 128*quarterSeparatedRowCharge paths k n p ≤ 3*(∑ i, (paths i).length)) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, upper, caps⟩ :=
    regularization_list_output_average_quarter_full_of_separated_row_charge paths simple allowed
      hn hp vertices indices (by omega)
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, upper, caps⟩

/-- A mass-retaining quarter with low separated-row charge gives the
output-average witness at the original budgets. At low reference mass
the elementary witness suffices. -/
theorem regularization_list_output_average_full_of_separated_quarter_row_charge
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (charge : 396*max n p < M →
      ∃ A : Finset (Fin n), A.card ≤ n/4 ∧ ∃ B : Finset (Fin p), B.card ≤ p/4 ∧
        let Q := relabelListPathsFin (restrictListPaths paths A B)
        let m := ∑ i, (Q i).length
        M ≤ 33*m ∧ 128*quarterSeparatedRowCharge Q k n p ≤ 3*m) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 2112*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  by_cases low : M ≤ 396*max n p
  · let R := min M (392*max n p)
    have nLe : n ≤ R := le_min dense (by have bound := Nat.le_max_left n p; omega)
    have pLe : p ≤ R := le_min long (by have bound := Nat.le_max_right n p; omega)
    obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, bound, caps⟩ :=
      regularization_list_output_average_of_linear_mass false hn hp nLe pLe (min_le_right _ _)
    exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree,
      by dsimp [R] at keep; omega, bound.trans (min_le_left _ _), caps⟩
  obtain ⟨A, aFit, B, bFit, mass, small⟩ := charge (Nat.lt_of_not_ge low)
  let quarter := restrictListPaths paths A B
  let Q := relabelListPathsFin quarter
  let m := ∑ i, (Q i).length
  have quarterSimple i : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  obtain ⟨ordSimple, ordAllowed, ordMass, _, _⟩ :=
    relabelListPathsFin_spec (half := false) quarter quarterSimple
      (restrictListPaths_fullFree simple allowed A B)
  have mUpper : m ≤ M := ordMass.trans_le
    ((restrictListPaths_total_length_le paths simple A B).trans upper)
  have enough : 12*n ≤ m := by
    change M ≤ 33*m at mass
    have budget := Nat.le_max_left n p
    omega
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, bound, caps⟩ :=
    regularization_list_output_average_quarter_full_of_small_separated_row_charge
      Q ordSimple ordAllowed hn hp
      (by simpa only [Fintype.card_coe] using aFit) (by simpa only [Fintype.card_coe] using bFit)
      enough small
  change M ≤ 33*m at mass
  change m ≤ 64*(∑ i, (clean i).length) at keep
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, bound.trans mUpper, caps⟩

end OnlineReachabilityPreservers
