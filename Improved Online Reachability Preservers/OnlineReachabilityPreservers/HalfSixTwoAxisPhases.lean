import OnlineReachabilityPreservers.HalfSixShiftedVertexBlocks
import OnlineReachabilityPreservers.HalfSixJointPhaseCharge

/-! Fit shifted vertex blocks before applying the post-mask row budget. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The finite rows obtained by indexing the occupied vertex copies. -/
noncomputable def indexedShiftedVertexRows {n r : ℕ} (paths : Fin r → List (Fin n))
    (D : ℕ) (shift : Fin n → ℕ) :=
  indexListPathsOnOccupied (shiftedListVertexPaths paths D shift)

/-- A safe vertex shift keeps every row length and caps the degree of
each occupied copy without introducing extra formal labels. -/
theorem indexedShiftedVertexRows_spec {n r D : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (shift : Fin n → ℕ) (positive : 0 < D)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 6) :
    let rows := indexedShiftedVertexRows paths D shift
    (∀ i, (rows i).Nodup ∧ (rows i).length = (paths i).length) ∧
      HalfBridgeFree (Before rows) 6 ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D := by
  let copies := shiftedListVertexPaths paths D shift
  obtain ⟨valid,allowed,degree⟩ := indexListPathsOnOccupied_halfFree_spec copies
    (fun i => (simple i).map (fun _ _ same => congrArg Prod.fst same))
    safe (shiftedListVertexPaths_degree_le paths D shift positive)
  exact ⟨fun i => ⟨(valid i).1,(valid i).2.trans (List.length_map _)⟩,allowed,degree⟩

/-- Once the shifted vertex copies are safe and inside the vertex
budget, apply the masked row budget with their degree bound. -/
theorem regularization_list_output_average_half_six_of_safe_copies_and_surviving_row_phases
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup)
    (shift : Fin n → ℕ) (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 6)
    (labels : (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤ n)
    (nonempty : (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D shift) L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      let rows := indexedShiftedVertexRows paths D shift
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨valid,allowed,degree⟩ := indexedShiftedVertexRows_spec paths simple shift positiveD safe
  let rows := indexedShiftedVertexRows paths D shift
  have mass : (∑ i, (rows i).length) = ∑ i, (paths i).length :=
    sum_congr rfl fun i _ => (valid i).2
  obtain ⟨v,vf,q,qf,clean,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_surviving_phase_charge rows (fun i => (valid i).1)
      allowed positiveL retentionPos degree nonempty (by rw [mass]; exact chargeBudget)
  exact ⟨v,vf.trans labels,q,qf,clean,legal,free,mass ▸ retained,mass ▸ within,caps⟩

/-- Keep the vertex terminals together at their prescribed shifts,
then fit the path budget on the surviving masked row phases. -/
theorem regularization_list_output_average_half_six_of_shifted_vertex_and_surviving_row_phases
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (shift : Fin n → ℕ) (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (keeps : ∀ v (terminal : HalfSixTerminalPattern paths v), terminal.cycle 2 < terminal.cycle 0 →
      (listVertexArrivalRank paths terminal.triangle.river v + shift v)/D =
        (listVertexArrivalRank paths (terminal.triangle.arc 1) v + shift v)/D)
    (labels : (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤ n)
    (nonempty : (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D shift) L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      let rows := indexedShiftedVertexRows paths D shift
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have safe := shiftedListVertexPaths_halfFree_six_of_terminal_pairs simple half
    (fun {i j x y} => @unique i j x y) D shift keeps
  exact regularization_list_output_average_half_six_of_safe_copies_and_surviving_row_phases
    paths simple shift positiveD positiveL retentionPos safe labels nonempty chargeBudget

/-- Both phase choices also yield a distinct nonempty family. -/
theorem regularization_literal_output_average_half_six_of_shifted_vertex_and_surviving_row_phases
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (shift : Fin n → ℕ) (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (hn : 0 < n) (hp : 0 < p)
    (vertexMass : n ≤ ∑ i, (paths i).length) (dense : p ≤ ∑ i, (paths i).length) (pCap : p ≤ n^2)
    (keeps : ∀ v (terminal : HalfSixTerminalPattern paths v), terminal.cycle 2 < terminal.cycle 0 →
      (listVertexArrivalRank paths terminal.triangle.river v + shift v)/D =
        (listVertexArrivalRank paths (terminal.triangle.arc 1) v + shift v)/D)
    (labels : (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤ n)
    (nonempty : (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D shift) L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      let rows := indexedShiftedVertexRows paths D shift
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_shifted_vertex_and_surviving_row_phases paths simple
        half (fun {i j x y} => @unique i j x y) shift positiveD positiveL retentionPos keeps labels nonempty chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers
