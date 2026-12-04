import OnlineReachabilityPreservers.MarkedComponentExactQuarterOutput

/-! Use ordinary degree blocks and marked row components for the
full-bridge case of exact-quarter output-average cleaning. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Ordinary degree blocks have a smaller upper bound on their
alphabet's contribution to peeling. -/
private theorem standardQuarterBinBudget {q m : ℕ} (positive : 0 < q) (dense : 2*q ≤ m) :
    let W := 2*m/q
    4 ≤ W ∧ q/4 + m/W ≤ q ∧ 2*W*(q/4 + m/W) ≤ 3*m := by
  let W := 2*m/q
  let C := W-W/4+1
  have four : 4 ≤ W := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  have cPos : 0 < C := by dsimp [C]; omega
  have cLe : C ≤ W := by dsimp [C]; omega
  have room : q/4 + m/C ≤ q := (quarterComponentBinBudget (m := m) positive).1
  have count := (Nat.add_le_add_left (Nat.div_le_div_left cLe cPos) (q/4)).trans room
  have q4 : 4*(q/4) ≤ q := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self q 4
  have head : 4*W*(q/4) ≤ 2*m := calc
    _ = (4*(q/4))*W := by ring
    _ ≤ q*W := Nat.mul_le_mul_right W q4
    _ = W*q := Nat.mul_comm _ _
    _ ≤ _ := Nat.div_mul_le_self (2*m) q
  have tail : 2*W*(m/W) ≤ 2*m := calc
    _ = 2*((m/W)*W) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self m W)
  refine ⟨four, count, ?_⟩
  change 2*W*(q/4+m/W) ≤ 3*m
  rw [Nat.mul_add]
  have left : 2*W*(q/4) ≤ m := by
    have eq : 4*W*(q/4) = 2*(2*W*(q/4)) := by ring
    rw [eq] at head
    omega
  omega

/-- Full-bridge exclusion needs marked component packing on rows only.
Ordinary degree copying has a smaller peeling charge. -/
theorem regularization_list_output_average_quarter_marked_rows_full {n p a b k : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (dense : 2*n ≤ ∑ i, (paths i).length)
    (rowRoom : let m := ∑ i, (paths i).length
      ∀ i, (paths i).toFinset.card ≤ 2*m/p ∨
        ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ (2*m/p)/4) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 6*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let m := ∑ i, (paths i).length
  let D := 2*m/n
  let L := 2*m/p
  let copied := splitListVertices paths D
  let pieces := markedComponentPackedRows copied k L
  obtain ⟨dWide, vBudget, vLoss⟩ := standardQuarterBinBudget hn dense
  have dPos : 0 < D := by change 4 ≤ D at dWide; omega
  have copiedMass : (∑ i, (copied i).length) = m :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple (i : Fin b) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    allowed.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (simple i) step)
  have copiedRoom : markedRowRoomAt copied k L :=
    projectedMarkedRowRoom (fun x => x.fst) simple (splitListVertices_project paths D) rowRoom
  have pieceSimple (i) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist copied k L i).nodup (copiedSimple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) copiedSimple copiedAllowed
  have pieceLength : ∀ i, (pieces i).length ≤ L :=
    markedComponentPackedRows_length_of_local_room copiedSimple (Nat.div_le_self L 4) copiedRoom
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ D := by
    apply (markedComponentPackedRows_degree copied k L v).trans
    have eq : (fun i => (copied i).toFinset) = splitVertices (fun i => (paths i).toFinset) D :=
      funext (splitListVertices_toFinset paths D)
    rw [eq]
    exact splitVertices_degree _ dPos v
  have pieceMass : (∑ i, (pieces i).length) = m :=
    (markedComponentPackedRows_mass copied copiedSimple k L).trans copiedMass
  have vCount : Fintype.card (ListVertexBlockIndex paths D) ≤ n/4 + m/D := by
    have first := (regularization_list_counts paths simple (D := D) (L := 1) dPos (by decide)).1
    exact first.trans (Nat.add_le_add_right (by simpa only [Fintype.card_fin] using vertices) _)
  have iCount : Fintype.card (MarkedComponentRow copied k L) ≤ p/4 + m/(L-L/4+1) := by
    have count := (markedComponentPackedRows_count_of_local_room copiedSimple
      (Nat.div_le_self L 4) copiedRoom).trans (Nat.add_le_add_right indices _)
    rwa [copiedMass] at count
  obtain ⟨iBudget, iLoss⟩ := quarterComponentBinBudget (m := m) hp
  have vCharge : 2*D*Fintype.card (ListVertexBlockIndex paths D) ≤ 3*m :=
    (Nat.mul_le_mul_left (2*D) vCount).trans vLoss
  have iCharge : 6*L*Fintype.card (MarkedComponentRow copied k L) ≤ 11*m :=
    (Nat.mul_le_mul_left (6*L) iCount).trans iLoss
  have loss :
      (6 : ℝ)*((D : ℝ)/4 * Fintype.card (ListVertexBlockIndex paths D) +
        (L : ℝ)/4 * Fintype.card (MarkedComponentRow copied k L)) +
      ((∑ i, (pieces i).length : ℕ) : ℝ) ≤ 6*((∑ i, (pieces i).length : ℕ) : ℝ) := by
    rw [pieceMass]
    have v : 2*(D : ℝ)*Fintype.card (ListVertexBlockIndex paths D) ≤ 3*(m : ℝ) := by
      exact_mod_cast vCharge
    have r : 6*(L : ℝ)*Fintype.card (MarkedComponentRow copied k L) ≤ 11*(m : ℝ) := by
      exact_mod_cast iCharge
    linarith only [v, r]
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retained, bounded, caps⟩ :=
    regularization_list_output_average_peel_after_caps (retention := 6) pieces pieceSimple pieceFree
      (vCount.trans vBudget) (iCount.trans iBudget) pieceLength pieceDegree loss
  rw [pieceMass] at retained bounded
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retained, bounded, caps⟩

/-- In the dense branch, full-bridge cleaning tests only retained
rows at the guaranteed exact-quarter length width. -/
theorem regularization_list_output_average_full_of_retained_marked_rows_dense
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (high : 392*max n p < M)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length) ≤ M)
    (room : markedRowRoomAt paths k (2*quarterProductLowerMass n p (∑ i, (paths i).length)/p)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 198*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  obtain ⟨A, B, aFit, bFit, selected, lower⟩ :=
    restrictListPaths_quarter_exact_dense paths simple retained high
  let K := ∑ i, (paths i).length
  let quarter := restrictListPaths paths A B
  let m := ∑ i : B, (quarter i).length
  have lowerMass : quarterProductLowerMass n p K ≤ m :=
    quarterProduct_lower_mass hn hp selected
  have width : 2*quarterProductLowerMass n p K/p ≤ 2*m/p :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 2 lowerMass)
  have onRectangle := (markedComponentQuarterRoom_transport (k := k) paths A B).2 _ width room
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have upperQuarter : m ≤ M := (restrictListPaths_total_length_le paths simple A B).trans upper
  obtain ⟨ordSimple, ordAllowed, ordMass, _, _⟩ := relabelListPathsFin_spec (half := false)
    quarter quarterSimple (restrictListPaths_fullFree simple allowed A B)
  change M ≤ 33*m at lower
  have enough : 2*n ≤ m := by have le := le_max_left n p; omega
  have ordRoom : markedRowRoomAt (relabelListPathsFin quarter) k
      (2*(∑ i, (relabelListPathsFin quarter i).length)/p) := by
    rwa [ordMass]
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
    regularization_list_output_average_quarter_marked_rows_full _ ordSimple ordAllowed hn hp
      (by simpa only [Fintype.card_coe] using aFit) (by simpa only [Fintype.card_coe] using bFit)
      (by rwa [ordMass]) ordRoom
  rw [ordMass] at keep bound
  change m ≤ 6*(∑ i, (clean i).length) at keep
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega,
    bound.trans upperQuarter, caps⟩

/-- Full-mode output-average cleaning needs only the retained row
condition in the dense case. -/
theorem regularization_list_output_average_full_of_retained_marked_rows
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length) ≤ M)
    (room : 392*max n p < M →
      markedRowRoomAt paths k (2*quarterProductLowerMass n p (∑ i, (paths i).length)/p)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · exact regularization_list_output_average_of_linear_mass false hn hp dense long low
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
    regularization_list_output_average_full_of_retained_marked_rows_dense
      paths simple allowed hn hp (Nat.lt_of_not_ge low) retained upper (room (Nat.lt_of_not_ge low))
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega, bound, caps⟩

/-- The retained row test suffices for distinct nonempty full-mode
outputs at cutoffs of at least two. -/
theorem regularization_literal_output_average_full_of_retained_marked_rows
    {n p k : ℕ} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (retained : (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length))
    (room : 392*max n p < (∑ i, (paths i).length) →
      markedRowRoomAt kept k (2*quarterProductLowerMass n p (∑ i, (kept i).length)/p)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible false k clean ∧
      M ≤ 7056*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have keptSimple (i) := (sub i).nodup (valid i).2
  have keptAllowed := localOrderAdmissible_of_sublist (fun i => (valid i).2) sub allowed
  have upper : (∑ i, (kept i).length) ≤ ∑ i, (paths i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, keep, bound, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense
      (fun long => regularization_list_output_average_full_of_retained_marked_rows
        kept keptSimple keptAllowed hn hp dense long retained upper room)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, keep, bound, caps⟩

end OnlineReachabilityPreservers
