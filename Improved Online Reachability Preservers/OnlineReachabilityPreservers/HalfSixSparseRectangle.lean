import OnlineReachabilityPreservers.HalfSixAlignedRectangle

/-! Bound the combined support charge by selecting a sparser rectangle. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- A bound on the joint cost of support and the prescribed mask leaves
at least one twenty-fourth of the mass when the row split fits. Both
support counts in this cost are evaluated before erasure. -/
theorem regularization_list_output_average_half_six_of_joint_support_debit
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → Fin L)
    (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (jointDebit : let M := ∑ i, (rows i).length
      6*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val))+
        24*(halfSixJointPhaseMask rows offset).card ≤ 23*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 24*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let original := halfSixJointPhaseMask rows offset
  let phase (i : Fin r) := (offset i).val
  let V₀ := univ.biUnion fun i => (rows i).toFinset
  let R₀ := occupiedShiftedHalfSixBlockCount rows L phase
  let V₁ := maskedShiftedHalfSixVertices rows (L := L) phase original
  let R₁ := maskedShiftedHalfSixOccupied rows (L := L) phase original
  have vertexSubset : V₁ ⊆ V₀ := by
    intro v hit
    obtain ⟨j,_,on⟩ := mem_biUnion.mp hit
    have unmasked := (maskedShiftedHalfSixBlocks_sublist rows phase original j).subset (List.mem_toFinset.mp on)
    have fromRow : v ∈ rows j.fst := (List.mem_filter.mp unmasked).1
    exact mem_biUnion.mpr ⟨j.fst,mem_univ _,List.mem_toFinset.mpr fromRow⟩
  have rowCount : R₁.card ≤ R₀ := maskedShiftedHalfSixOccupied_card_le_raw rows phase original
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  obtain ⟨v,vf,q,qf,clean,valid,legal,retains,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_surviving_support
      rows simple half phase positive original (rowCount.trans rowFit)
      (fun x => (maskedShiftedHalfSixBlocks_degree_le rows phase original x).trans (degree x)) opposite corners
  let M := ∑ i, (rows i).length
  let C := ∑ i, (clean i).length
  have vertexLoss : 4*(((D-1)/4)*V₁.card) ≤ D*V₀.card := by
    rw [← Nat.mul_assoc]
    have width := (Nat.div_mul_le_self (D-1) 4).trans (Nat.sub_le D 1)
    rw [Nat.mul_comm ((D-1)/4) 4] at width
    exact Nat.mul_le_mul width (card_le_card vertexSubset)
  have pathLoss : 4*(((L-1)/4)*R₁.card) ≤ L*R₀ := by
    rw [← Nat.mul_assoc]
    have width := (Nat.div_mul_le_self (L-1) 4).trans (Nat.sub_le L 1)
    rw [Nat.mul_comm ((L-1)/4) 4] at width
    exact Nat.mul_le_mul width rowCount
  have base : M ≤ C+(original.card+((D-1)/4)*V₁.card+((L-1)/4)*R₁.card) := retains
  have debit : 6*(D*V₀.card+L*R₀)+24*original.card ≤ 23*M := jointDebit
  have enough : M ≤ 24*C := by omega
  exact ⟨v,vf,q,qf,clean,valid,legal,enough,within,caps⟩

/-- If the row split fits and the total rounded support debit and mask
size are small, the witness keeps at least a twenty-fourth of the
mass. The bound on the combined width budget uses counts before any
erasure. -/
theorem regularization_list_output_average_half_six_of_sparse_support_debit
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (offset : Fin r → Fin L)
    (positive : 0 < L) (rowFit : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (countDebit : let M := ∑ i, (rows i).length
      3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
        L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val)) ≤ 11*M)
    (maskDebit : 24*(halfSixJointPhaseMask rows offset).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 24*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_joint_support_debit
    rows simple half offset positive rowFit degree
  dsimp only at countDebit ⊢
  omega

private theorem sparse_width_bounds {b M : ℕ} (positive : 0 < b) (dense : b ≤ M) :
    0 < 4*M/b ∧ 3*M ≤ (4*M/b)*b ∧ (4*M/b)*b ≤ 4*M := by
  have split := Nat.mod_add_div (4*M) b
  have rem := Nat.mod_lt (4*M) positive
  refine ⟨Nat.div_pos (by omega) positive,?_,Nat.div_mul_le_self _ _⟩
  rw [Nat.mul_comm ((4*M)/b) b]
  omega

/-- Select a sparse aligned rectangle with occupied row and vertex
startup charges in the original budgets. These charges can be used
for a zero-phase split or averaged over all common row phases. -/
theorem exists_aligned_half_six_sparse_rectangle_with_startup_debits {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let D := 4*mass/n
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ x, (occurrences (fun i => (rows i).toFinset) x).card ≤ D) ∧
      3*(univ.filter fun i => rows i ≠ []).card ≤ p ∧ 3*mass ≤ L*p ∧
      3*(D*a+L*(univ.filter fun i => rows i ≠ []).card+mass) ≤ 11*mass := by
  let M := ∑ i, (paths i).length
  obtain ⟨arrivals,arrivalsCount,share⟩ := exists_sparse_weighted_support (b := 12)
    (fun i => (paths i).length) (by decide) (by simpa only [Fintype.card_fin] using largeP)
  simp only [Fintype.card_fin] at arrivalsCount
  let selected := keepArrivalRows paths arrivals
  have sub (i) : (selected i).Sublist (paths i) := by
    by_cases on : i ∈ arrivals <;> simp [selected,keepArrivalRows,on]
  have selectedSimple (i) := (sub i).nodup (simple i)
  have selectedMass : (∑ i, (selected i).length) = ∑ i ∈ arrivals, (paths i).length := calc
    _ = ∑ i, if i ∈ arrivals then (paths i).length else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases on : i ∈ arrivals <;> simp [selected,keepArrivalRows,on]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have selectedLower : M ≤ 23*(∑ i, (selected i).length) := by rw [selectedMass]; exact share
  have selectedUpper : (∑ i, (selected i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨vertices,verticesCount,verticesSub,restrictedSimple,verticesMass,verticesUpper⟩ :=
    exists_half_six_sparse_weighted_vertex_support selected selectedSimple (b := 12) (by decide) largeN
  let restricted := keepVertexSetInRows selected vertices
  let mass := ∑ i, (restricted i).length
  let D := 4*mass/n
  let L := 4*mass/p
  have restrictedSub (i) : (restricted i).Sublist (paths i) := (verticesSub i).trans (sub i)
  have lower : M ≤ 529*mass := selectedLower.trans ((Nat.mul_le_mul_left 23 verticesMass).trans_eq (by ring))
  have upper : mass ≤ M := verticesUpper.trans selectedUpper
  have nMass : n ≤ mass := Nat.le_of_mul_le_mul_left (denseV.trans lower) (by decide : 0 < 529)
  have pMass : p ≤ mass := Nat.le_of_mul_le_mul_left (denseR.trans lower) (by decide : 0 < 529)
  have ⟨Dpos,Dwide,Dupper⟩ := sparse_width_bounds (by omega : 0 < n) nMass
  have ⟨Lpos,Lwide,Lupper⟩ := sparse_width_bounds (by omega : 0 < p) pMass
  change 0 < D at Dpos
  change 3*mass ≤ D*n at Dwide
  change D*n ≤ 4*mass at Dupper
  change 0 < L at Lpos
  change 3*mass ≤ L*p at Lwide
  change L*p ≤ 4*mass at Lupper
  have restrictedHalf : HalfBridgeFree (Before restricted) 6 := by
    intro k hk b early
    exact half hk (b.mapPaths id Function.injective_id fun i _ _ step =>
      listBefore_of_sublist (simple i) (restrictedSub i) step) early
  have widthLower : 4*(M/529)/n ≤ D := by
    have shareMass : M/529 ≤ mass := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using lower)
    exact Nat.div_le_div_right (Nat.mul_le_mul_left 4 shareMass)
  have restrictedCharge (v : Fin n) : (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals restricted v, (ranks.2-ranks.1)) < D :=
    (halfSixAlignmentTerminalRankCharge_sublist_le simple restrictedSub v).trans_lt ((charge v).trans_le widthLower)
  obtain ⟨shift,low,_,safe⟩ :=
    exists_shiftedListVertexPaths_halfFree_six_of_alignment_terminal_charge_with_low_degree_zero restrictedSimple restrictedHalf restrictedCharge
  let copies := shiftedListVertexPaths restricted D (fun v => (shift v).val)
  let a := (univ.biUnion fun i => (copies i).toFinset).card
  let rows := indexListPathsOnOccupied copies
  have originalSupport : (univ.biUnion fun i => (restricted i).toFinset).card ≤ n/12 := by
    rw [← verticesCount]
    apply card_le_card
    intro v on
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp on
    exact (mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp hit)).2
  have labelDebit : D*a ≤ D*(n/12)+2*mass :=
    (shiftedListVertexPaths_support_charge restricted restrictedSimple Dpos
      (fun v => (shift v).val) (fun v => (shift v).isLt) low).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left D originalSupport) _)
  have vertexQuarter : 3*(D*(n/12)) ≤ mass := by
    have fit := Nat.mul_le_mul_left D (Nat.mul_div_le n 12)
    nlinarith only [fit,Dupper]
  have pathQuarter : 3*(L*(p/12)) ≤ mass := by
    have fit := Nat.mul_le_mul_left L (Nat.mul_div_le p 12)
    nlinarith only [fit,Lupper]
  have vertexFit : a ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ Dpos
    nlinarith only [labelDebit,vertexQuarter,Dwide]
  have copiedSimple (i) : (copies i).Nodup := (restrictedSimple i).map (fun _ _ e => congrArg Prod.fst e)
  obtain ⟨valid,allowed,degrees⟩ := indexListPathsOnOccupied_halfFree_spec copies copiedSimple safe
    (shiftedListVertexPaths_degree_le restricted D (fun v => (shift v).val) Dpos)
  have lengthEq (i) : (rows i).length = (restricted i).length :=
    (valid i).2.trans (List.length_map _)
  have rowMass : (∑ i, (rows i).length) = mass := sum_congr rfl fun i _ => lengthEq i
  have arrivalSupport : (univ.filter fun i => rows i ≠ []).card ≤ p/12 := by
    rw [← arrivalsCount]
    apply card_le_card
    intro i on
    by_contra absent
    have erased : selected i = [] := by simp [selected,keepArrivalRows,absent]
    have empty : rows i = [] := List.length_eq_zero_iff.mp (by rw [lengthEq]; simp [restricted,keepVertexSetInRows,erased])
    exact (mem_filter.mp on).2 empty
  have rowStartup : 3*(univ.filter fun i => rows i ≠ []).card ≤ p := by
    have count := (Nat.mul_le_mul_left 12 arrivalSupport).trans (Nat.mul_div_le p 12)
    omega
  have rowCharge := Nat.mul_le_mul_left L arrivalSupport
  have totalDebit : 3*(D*a+L*(univ.filter fun i => rows i ≠ []).card+mass) ≤ 11*mass := by
    nlinarith only [labelDebit,rowCharge,vertexQuarter,pathQuarter]
  refine ⟨a,vertexFit,rows,?_⟩
  dsimp only
  rw [rowMass]
  exact ⟨lower,upper,Lpos,fun i => (valid i).1,allowed,degrees,rowStartup,Lwide,totalDebit⟩

/-- Under the rank-interval condition at the smaller degree width,
a sufficiently dense family has a sparse aligned rectangle whose
unmasked support charge leaves a margin for row erasure and peeling.
A sufficiently small mask at phase zero then yields all four caps. -/
theorem exists_aligned_half_six_sparse_rectangle_with_support_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let D := 4*mass/n
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ x, (occurrences (fun i => (rows i).toFinset) x).card ≤ D) ∧
      occupiedShiftedHalfSixBlockCount rows L (fun _ => 0) ≤ p ∧
      3*(D*a+L*occupiedShiftedHalfSixBlockCount rows L (fun _ => 0)) ≤ 11*mass ∧
      ∀ offset : Fin p → Fin L, (∀ i, (offset i).val = 0) →
        24*(halfSixJointPhaseMask rows offset).card ≤ mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ 12696*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,vertexFit,rows,lower,upper,Lpos,valid,allowed,degrees,support,Lwide,startup⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_startup_debits paths simple half largeN largeP denseV denseR charge
  let M := ∑ i, (paths i).length
  let mass := ∑ i, (rows i).length
  let D := 4*mass/n
  let L := 4*mass/p
  let Q := occupiedShiftedHalfSixBlockCount rows L (fun _ => 0)
  change 0 < L at Lpos
  change 3*mass ≤ L*p at Lwide
  change 3*(D*a+L*(univ.filter fun i => rows i ≠ []).card+mass) ≤ 11*mass at startup
  have rowDebit : L*Q ≤ L*(univ.filter fun i => rows i ≠ []).card+mass :=
    shiftedHalfSix_zero_phase_width_charge rows valid Lpos
  have pathFit : Q ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ Lpos
    have supportDebit := Nat.mul_le_mul_left L support
    nlinarith only [rowDebit,supportDebit,Lwide]
  have totalDebit : 3*(D*a+L*Q) ≤ 11*mass := by omega
  refine ⟨a,vertexFit,rows,lower,upper,Lpos,valid,allowed,degrees,pathFit,totalDebit,?_⟩
  intro offset zero smallMask
  have phase : (fun i => (offset i).val) = fun _ => 0 := funext zero
  have raw : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ p := by
    rw [phase]
    exact pathFit
  have sourceSupport : (univ.biUnion fun i => (rows i).toFinset).card ≤ a := by
    simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (univ.biUnion fun i => (rows i).toFinset))
  have debit : 3*(D*(univ.biUnion fun i => (rows i).toFinset).card+
      L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val)) ≤ 11*(∑ i, (rows i).length) := by
    rw [phase]
    exact (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.mul_le_mul_left D sourceSupport) _)).trans totalDebit
  have mask : 24*(halfSixJointPhaseMask rows offset).card ≤ ∑ i, (rows i).length := smallMask
  obtain ⟨v,vFits,q,qFits,clean,legal,cleanSafe,keeps,inside,caps⟩ :=
    regularization_list_output_average_half_six_of_sparse_support_debit rows (fun i => valid i)
      allowed offset Lpos raw degrees debit mask
  have keptMass : M ≤ 12696*(∑ i, (clean i).length) := by
    have scale := Nat.mul_le_mul_left 529 keeps
    exact lower.trans (scale.trans_eq (by ring))
  exact ⟨v,vFits.trans vertexFit,q,qFits,clean,legal,cleanSafe,keptMass,inside.trans upper,caps⟩

/-- The sparse rectangle and its zero-phase mask bound also yield
a distinct nonempty output within the literal count budgets. -/
theorem exists_aligned_half_six_sparse_rectangle_with_literal_output {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (largeN : 12 ≤ n) (largeP : 12 ≤ p) (pCap : p ≤ n^2)
    (denseV : 529*n ≤ ∑ i, (paths i).length) (denseR : 529*p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*((∑ i, (paths i).length)/529)/n) :
    let M := ∑ i, (paths i).length
    ∃ a ≤ n, ∃ rows : Fin p → List (Fin a),
      let mass := ∑ i, (rows i).length
      let D := 4*mass/n
      let L := 4*mass/p
      M ≤ 529*mass ∧ mass ≤ M ∧ 0 < L ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ x, (occurrences (fun i => (rows i).toFinset) x).card ≤ D) ∧
      occupiedShiftedHalfSixBlockCount rows L (fun _ => 0) ≤ p ∧
      3*(D*a+L*occupiedShiftedHalfSixBlockCount rows L (fun _ => 0)) ≤ 11*mass ∧
      ∀ offset : Fin p → Fin L, (∀ i, (offset i).val = 0) →
        24*(halfSixJointPhaseMask rows offset).card ≤ mass →
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ (18*12696)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,fit,rows,lower,upper,positive,valid,safe,degree,pathFit,debit,output⟩ :=
    exists_aligned_half_six_sparse_rectangle_with_support_debit paths simple half largeN largeP denseV denseR charge
  refine ⟨a,fit,rows,lower,upper,positive,valid,safe,degree,pathFit,debit,?_⟩
  intro offset zero mask
  obtain ⟨v,vFits,q,qFits,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6) (retention := 12696)
      (by decide) (by omega) (by omega) (by omega) (by omega) pCap (output offset zero mask)
  exact ⟨v,vFits,q,qFits,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers
