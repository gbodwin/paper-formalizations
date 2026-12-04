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

/-- After degree capping, charge for the full copied alphabet and for
row packing at the actual retained mass. -/
theorem regularization_list_output_average_quarter_full_after_degree_caps
    {V : Type*} [LinearOrder V] [Fintype V] {n p b k D m E : ℕ}
    (copied : Fin b → List V) (copiedSimple : ∀ i, (copied i).Nodup)
    (copiedAllowed : localOrderAdmissible false k copied)
    (hp : 0 < p) (indices : b ≤ p/4) (vFit : Fintype.card V ≤ n)
    (copiedMass : (∑ i, (copied i).length) = m)
    (degree : ∀ v, (occurrences (fun i => (copied i).toFinset) v).card ≤ D)
    (repair : ∃ kept : Fin b → List V,
      (∀ i, (kept i).Sublist (copied i)) ∧
        m ≤ (∑ i, (kept i).length) + E ∧ markedRowRoomAt kept k (2*m/p)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      13*m ≤ 24*(∑ i, (clean i).length) + 16*E + 6*D*Fintype.card V ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, retained, rowRoom⟩ := repair
  let L := 2*m/p
  let K := ∑ i, (kept i).length
  let pieces := markedComponentPackedRows kept k L
  have keptSimple i := (sub i).nodup (copiedSimple i)
  have keptAllowed := localOrderAdmissible_of_sublist copiedSimple sub copiedAllowed
  have keptUpper : K ≤ m :=
    (sum_le_sum fun i _ => (sub i).length_le).trans_eq copiedMass
  have pieceSimple (i) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist kept k L i).nodup (keptSimple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) keptSimple keptAllowed
  have pieceLength : ∀ i, (pieces i).length ≤ L :=
    markedComponentPackedRows_length_of_local_room keptSimple (Nat.div_le_self L 4) rowRoom
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ D := by
    apply (markedComponentPackedRows_degree kept k L v).trans
    have mono : occurrences (fun i => (kept i).toFinset) v ⊆
        occurrences (fun i => (copied i).toFinset) v := by
      intro i on
      apply mem_occurrences.mpr
      have present := (mem_occurrences (marks := fun j : Fin b => (kept j).toFinset)).mp on
      exact List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp present))
    exact (card_le_card mono).trans (degree v)
  have pieceMass : (∑ i, (pieces i).length) = K :=
    markedComponentPackedRows_mass kept keptSimple k L
  let C := L-L/4+1
  have iCount : Fintype.card (MarkedComponentRow kept k L) ≤ p/4 + K/C :=
    (markedComponentPackedRows_count_of_local_room keptSimple
      (Nat.div_le_self L 4) rowRoom).trans (Nat.add_le_add_right indices _)
  have iCountUpper : Fintype.card (MarkedComponentRow kept k L) ≤ p/4 + m/C :=
    iCount.trans (Nat.add_le_add_left (Nat.div_le_div_right keptUpper) _)
  have iBudget : p/4 + m/C ≤ p := (quarterComponentBinBudget (m := m) hp).1
  have floor : 4*(p/4) ≤ p := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self p 4
  have initial : 4*L*(p/4) ≤ 2*m := calc
    _ = L*(4*(p/4)) := by ring
    _ ≤ L*p := Nat.mul_le_mul_left L floor
    _ ≤ 2*m := Nat.div_mul_le_self (2*m) p
  have blocks : 3*L ≤ 4*C := by
    have bound : 4*(L/4) ≤ L := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self L 4
    dsimp [C]
    omega
  have retainedCharge : 3*L*(K/C) ≤ 4*K := calc
    _ ≤ 4*C*(K/C) := Nat.mul_le_mul_right (K/C) blocks
    _ = 4*((K/C)*C) := by ring
    _ ≤ 4*K := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self K C)
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, bound, caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps pieces pieceSimple pieceFree
      vFit (iCountUpper.trans iBudget) pieceLength pieceDegree
  rw [pieceMass] at keep bound
  have initialReal : 4*(L : ℝ)*(p/4 : ℕ) ≤ 2*(m : ℝ) := by
    exact_mod_cast initial
  have retainedReal : 3*(L : ℝ)*(K/C : ℕ) ≤ 4*(K : ℝ) := by
    exact_mod_cast retainedCharge
  have rowReal : (L : ℝ)*Fintype.card (MarkedComponentRow kept k L) ≤
      (L : ℝ)*((p/4 : ℕ) + (K/C : ℕ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast iCount
  have repairReal : (m : ℝ) ≤ (K : ℝ) + E := by exact_mod_cast retained
  have retainedClean : 13*m ≤ 24*(∑ i, (clean i).length) + 16*E + 6*D*Fintype.card V := by
    exact_mod_cast (show 13*(m : ℝ) ≤ 24*(∑ i, (clean i).length : ℕ) + 16*(E : ℝ) +
      6*(D : ℝ)*Fintype.card V by
        linarith only [keep, initialReal, retainedReal, rowReal, repairReal])
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retainedClean, bound.trans keptUpper, caps⟩

/-- Full-mode cleaning permits a supplied same-index repair after ordinary
degree copying. The row count accounts for the mass left by that repair. -/
theorem regularization_list_output_average_quarter_full_of_copied_row_repair {n p a b k E : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (dense : 2*n ≤ ∑ i, (paths i).length)
    (repair : let m := ∑ i, (paths i).length
      let copied := splitListVertices paths (2*m/n)
      ∃ kept : Fin b → List (ListVertexBlockIndex paths (2*m/n)),
        (∀ i, (kept i).Sublist (copied i)) ∧
        m ≤ (∑ i, (kept i).length) + E ∧ markedRowRoomAt kept k (2*m/p)) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 6*(∑ i, (clean i).length) + 4*E ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let m := ∑ i, (paths i).length
  let D := 2*m/n
  let copied := splitListVertices paths D
  obtain ⟨dWide, vBudget, vLoss⟩ := standardQuarterBinBudget hn dense
  have dPos : 0 < D := by change 4 ≤ D at dWide; omega
  have copiedMass : (∑ i, (copied i).length) = m :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple (i : Fin b) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    allowed.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (simple i) step)
  have vCount : Fintype.card (ListVertexBlockIndex paths D) ≤ n/4 + m/D := by
    have first := (regularization_list_counts paths simple (D := D) (L := 1) dPos (by decide)).1
    exact first.trans (Nat.add_le_add_right (by simpa only [Fintype.card_fin] using vertices) _)
  have vCharge : 2*D*Fintype.card (ListVertexBlockIndex paths D) ≤ 3*m :=
    (Nat.mul_le_mul_left (2*D) vCount).trans vLoss
  have degree v : (occurrences (fun i => (copied i).toFinset) v).card ≤ D := by
    simp only [copied, splitListVertices_toFinset]
    exact splitVertices_degree _ dPos v
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, upper, caps⟩ :=
    regularization_list_output_average_quarter_full_after_degree_caps copied copiedSimple copiedAllowed
      hp indices (vCount.trans vBudget) copiedMass degree repair
  have charge : 6*D*Fintype.card (ListVertexBlockIndex paths D) ≤ 9*m := by
    have eq : 6*D*Fintype.card (ListVertexBlockIndex paths D) =
        3*(2*D*Fintype.card (ListVertexBlockIndex paths D)) := by ring
    omega
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, upper, caps⟩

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
  let copied := splitListVertices paths D
  have copiedMass : (∑ i, (copied i).length) = m :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  obtain ⟨v, vFit, q, qFit, clean, simpleClean, allowedClean, keep, upper, caps⟩ :=
    regularization_list_output_average_quarter_full_of_copied_row_repair (E := 0)
      paths simple allowed hn hp vertices indices dense
      ⟨copied, fun _ => List.Sublist.refl _, by
        change m ≤ (∑ i, (copied i).length) + 0
        rw [copiedMass, add_zero],
        projectedMarkedRowRoom (fun x => x.fst) simple (splitListVertices_project paths D) rowRoom⟩
  exact ⟨v, vFit, q, qFit, clean, simpleClean, allowedClean,
    by simpa only [mul_zero, add_zero] using keep, upper, caps⟩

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
