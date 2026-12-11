import OnlineReachabilityPreservers.HalfSixVertexPhaseBudget

/-! Test the entire relabeled terminal pattern before charging row phases. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- In a shifted vertex split, no additional half-six obstruction can
occur unless some original terminal pattern survives all six joins. -/
theorem shiftedListVertexPaths_halfFree_six_iff_no_surviving_pattern {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V] {paths : I → List V} {D : ℕ}
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (shift : V → Fin D) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun v => (shift v).val))) 6 ↔
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks
        (fun i u => (listVertexArrivalRank paths i u+(shift u).val)/D) :=
  rankedListVertexPaths_halfFree_six_iff_no_surviving_pattern simple half
    (fun {i j x y} => @unique i j x y) _

/-- The tested phase vectors use the exact occupied label budget and
require no surviving terminal pattern. -/
noncomputable def halfSixGlobalVertexPhaseAssignments {n r : ℕ} (paths : Fin r → List (Fin n))
    (D : ℕ) : Finset (Fin n → Fin D) :=
  univ.filter fun shift =>
    (∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card D (shift v).val) ≤ n ∧
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks
        (fun i u => (listVertexArrivalRank paths i u+(shift u).val)/D)

/-- Membership in the finite set is exact for the original vertex
budget and half-six safety of the relabeled rows. -/
theorem mem_halfSixGlobalVertexPhaseAssignments_iff {n r D : ℕ}
    (paths : Fin r → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (positive : 0 < D) (shift : Fin n → Fin D) :
    shift ∈ halfSixGlobalVertexPhaseAssignments paths D ↔
      (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤ n ∧
        HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun v => (shift v).val))) 6 := by
  rw [shiftedListVertexPaths_occupied_count_eq_sum paths positive shift,
    shiftedListVertexPaths_halfFree_six_iff_no_surviving_pattern simple half
      (fun {i j x y} => @unique i j x y) shift]
  simp [halfSixGlobalVertexPhaseAssignments]

/-- Keep candidate vertex phases that admit a masked row assignment within the path budget. -/
noncomputable def halfSixUsableVertexPhasesIn {n r D : ℕ} (paths : Fin r → List (Fin n))
    (L p : ℕ) (candidates : Finset (Fin n → Fin D)) : Finset (Fin n → Fin D) :=
  candidates.filter fun shift =>
    (halfSixSurvivingPhaseAssignments (indexedShiftedVertexRows paths D (fun v => (shift v).val)) L p).Nonempty

/-- Keep only safe, budgeted vertex assignments that admit at least
one feasible masked row assignment. -/
noncomputable def halfSixJointUsableVertexPhases {n r : ℕ} (paths : Fin r → List (Fin n))
    (D L p : ℕ) : Finset (Fin n → Fin D) :=
  halfSixUsableVertexPhasesIn paths L p (halfSixGlobalVertexPhaseAssignments paths D)

/-- For a fixed vertex assignment, average its rounded charge over
its feasible row phases only. -/
noncomputable def halfSixConditionalRowCharge {n r D : ℕ} (paths : Fin r → List (Fin n))
    (L p : ℕ) (shift : Fin n → Fin D) : ℚ :=
  let rows := indexedShiftedVertexRows paths D (fun v => (shift v).val)
  𝔼 rowPhase ∈ halfSixSurvivingPhaseAssignments rows L p,
    (halfSixSurvivingPhaseCharge rows D rowPhase : ℚ)

/-- Choose a usable vertex phase with small conditional row charge.
The outer average uses exactly the vertex assignments with a
feasible row phase. -/
theorem regularization_list_output_average_half_six_of_usable_vertex_phase_pool
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup)
    (candidates : Finset (Fin n → Fin D))
    (valid : ∀ shift ∈ candidates,
      (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤ n ∧
        HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun v => (shift v).val))) 6)
    (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (existsUsable : (halfSixUsableVertexPhasesIn paths L p candidates).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 shift ∈ halfSixUsableVertexPhasesIn paths L p candidates,
        halfSixConditionalRowCharge paths L p shift) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let feasible := halfSixUsableVertexPhasesIn paths L p candidates
  have mean : (𝔼 shift ∈ feasible, halfSixConditionalRowCharge paths L p shift) ≤
      𝔼 shift ∈ feasible, halfSixConditionalRowCharge paths L p shift := le_rfl
  obtain ⟨shift,member,small⟩ := exists_le_of_expect_le existsUsable mean
  obtain ⟨vertexFit,rowsFit⟩ := mem_filter.mp member
  obtain ⟨labels,safe⟩ := valid shift vertexFit
  apply regularization_list_output_average_half_six_of_safe_copies_and_surviving_row_phases paths simple
    (fun v => (shift v).val) positiveD positiveL retentionPos safe labels rowsFit
  have scales := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg retention : (0:ℚ) ≤ retention)
  exact (add_le_add_right scales _).trans chargeBudget

/-- Choose a usable vertex phase with small conditional row charge.
The outer average uses exactly the vertex assignments with a
feasible row phase. -/
theorem regularization_list_output_average_half_six_of_joint_vertex_and_row_charge
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (existsUsable : (halfSixJointUsableVertexPhases paths D L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 shift ∈ halfSixJointUsableVertexPhases paths D L p,
        halfSixConditionalRowCharge paths L p shift) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_half_six_of_usable_vertex_phase_pool paths simple
    (halfSixGlobalVertexPhaseAssignments paths D) (fun shift member =>
      (mem_halfSixGlobalVertexPhaseAssignments_iff paths simple half
        (fun {i j x y} => @unique i j x y) positiveD shift).mp member)
    positiveD positiveL retentionPos existsUsable chargeBudget

/-- The joint average also gives distinct nonempty output rows. -/
theorem regularization_literal_output_average_half_six_of_joint_vertex_and_row_charge
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (hn : 0 < n) (hp : 0 < p)
    (vertexMass : n ≤ ∑ i, (paths i).length) (dense : p ≤ ∑ i, (paths i).length) (pCap : p ≤ n^2)
    (existsUsable : (halfSixJointUsableVertexPhases paths D L p).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 shift ∈ halfSixJointUsableVertexPhases paths D L p,
        halfSixConditionalRowCharge paths L p shift) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_joint_vertex_and_row_charge paths simple
        half (fun {i j x y} => @unique i j x y) positiveD positiveL retentionPos existsUsable chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- Two singleton rows change the arrival ranks of vertex zero while
leaving the comparisons on the original eight rows intact. -/
def paddedUniqueTerminalRows (i : Fin 10) : List (Fin 9) :=
  ![[0],[0],[4,2],[0,2],[2,5],[2,6],[0,1],[1,2],[2,3],[3,4]] i

private instance (i : Fin 10) (x y : Fin 9) : Decidable (BeforeIn paddedUniqueTerminalRows i x y) := by
  unfold BeforeIn
  infer_instance

private def oldIndex (i : Fin 10) : Fin 8 := ⟨i.val-2,by omega⟩
private def oldVertex (v : Fin 9) : Fin 16 := Fin.castLE (by decide) v

set_option maxRecDepth 20000 in
private theorem original_comparison : ∀ (i : Fin 10) (x y : Fin 9),
    BeforeIn paddedUniqueTerminalRows i x y →
      2 ≤ i.val ∧ BeforeIn uniqueTerminalRows (oldIndex i) (oldVertex x) (oldVertex y) := by
  decide +kernel

private theorem paddedInput_halfFree : HalfBridgeFree (BeforeIn paddedUniqueTerminalRows) 6 := by
  intro k limit b earlier
  have lift {i x y} (h : BeforeIn paddedUniqueTerminalRows i x y) := original_comparison i x y h
  have arcStart (i) : 2 ≤ (b.arc i).val := (lift (b.arcStep i)).1
  have riverStart : 2 ≤ b.river.val := (lift b.riverStep).1
  have indexInj {i j : Fin 10} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (same : oldIndex i = oldIndex j) : i = j := by
    apply Fin.ext
    have : i.val-2 = j.val-2 := congrArg Fin.val same
    omega
  let mapped : Bridge (BeforeIn uniqueTerminalRows) k :=
    ⟨oldVertex ∘ b.vertex,oldIndex ∘ b.arc,oldIndex b.river,
      (Fin.castLE_injective (by decide : 9 ≤ 16)).comp b.distinctVertices,
      fun i j eq => b.distinctArcs (indexInj (arcStart i) (arcStart j) eq),
      fun i eq => b.river_ne_arc i (indexInj riverStart (arcStart i) eq),
      (lift b.riverStep).2,fun i => (lift (b.arcStep i)).2⟩
  apply uniqueTerminalRows_halfFree 6 limit mapped
  have early : (b.arc (Fin.last k)).val < b.river.val := earlier
  change (b.arc (Fin.last k)).val-2 < b.river.val-2
  have := arcStart (Fin.last k)
  omega

private def rowSource : Fin 10 → Fin 9 := ![0,0,4,0,2,2,0,1,2,3]
private def rowTarget : Fin 10 → Fin 9 := ![0,0,2,2,5,6,1,2,3,4]

set_option maxRecDepth 20000 in
private theorem padded_comparison : ∀ (i : Fin 10) (x y : Fin 9),
    BeforeIn paddedUniqueTerminalRows i x y → 2 ≤ i.val ∧ x = rowSource i ∧ y = rowTarget i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 512 in
private theorem triangle_rows : ∀ (r a b : Fin 10), 2 ≤ r.val → 2 ≤ a.val → 2 ≤ b.val →
    rowSource r = rowSource a → rowTarget a = rowSource b → rowTarget r = rowTarget b →
    r = 3 ∧ a = 6 ∧ b = 7 := by
  decide +kernel

private def zeroOffsets (_ : Fin 9) : Fin 3 := 0

private def basePattern : HalfSixTerminalPattern paddedUniqueTerminalRows 2 where
  triangle := threeListBridge (by decide : (6 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 6)
    (by decide : (3 : Fin 10) ≠ 7) (x := 0) (y := 1) (z := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  terminal := rfl
  cycle := ![8,9,2]
  distinctCycleRows := fun {_ _} => (by decide +kernel : ∀ i j : Fin 3,
      (![8,9,2] : Fin 3 → Fin 10) i = ![8,9,2] j → i = j) _ _
  river_ne_cycle := by decide +kernel
  arc_ne_cycle := by decide +kernel
  firstCorner := 3
  secondCorner := 4
  outStep := by decide +kernel
  middleStep := by decide +kernel
  inStep := by decide +kernel
  earlier := by decide +kernel

/-- At block width three, the full terminal-pattern test fits the
nine-label budget on this fixture. Every phase satisfying the local
terminal test must use at least ten labels. -/
theorem paddedUniqueTerminalRows_global_width_three_budget :
    (fun _ : Fin 9 => (0 : Fin 3)) ∈ halfSixGlobalVertexPhaseAssignments paddedUniqueTerminalRows 3 ∧
      ¬ ∃ shift : Fin 9 → Fin 3,
        (∀ v, shift v ∈ halfSixTerminalSafeOffsets paddedUniqueTerminalRows v 3) ∧
          (univ.biUnion fun i =>
            (shiftedListVertexPaths paddedUniqueTerminalRows 3 (fun v => (shift v).val) i).toFinset).card ≤ 9 := by
  constructor
  · simp only [halfSixGlobalVertexPhaseAssignments,mem_filter,mem_univ,true_and]
    refine ⟨?_,?_⟩
    · decide +kernel
    · intro v p live
      obtain ⟨rOn,rStart,rEnd⟩ := padded_comparison _ _ _ p.triangle.riverStep
      obtain ⟨aOn,aStart,aEnd⟩ := padded_comparison _ _ _ (p.triangle.arcStep 0)
      obtain ⟨bOn,bStart,bEnd⟩ := padded_comparison _ _ _ (p.triangle.arcStep 1)
      obtain ⟨river,first,_⟩ := triangle_rows _ _ _ rOn aOn bOn
        (rStart.symm.trans aStart) (aEnd.symm.trans bStart) (rEnd.symm.trans bEnd)
      have vertex : p.triangle.vertex 0 = 0 := by rw [rStart,river]; rfl
      have join := live.1
      rw [river,first,vertex] at join
      exact (by decide +kernel : ¬ (listVertexArrivalRank paddedUniqueTerminalRows 3 0 +
        (zeroOffsets 0).val)/3 = (listVertexArrivalRank paddedUniqueTerminalRows 6 0 + (zeroOffsets 0).val)/3) join
  · rintro ⟨shift,allowed,budget⟩
    have terminalAllowed := mem_halfSixTerminalSafeOffsets_iff.mp (allowed 2)
    have nonzero : shift 2 ≠ 0 := by
      intro zero
      have earlier : basePattern.cycle 2 < basePattern.cycle 0 := by
        change (2 : Fin 10) < 8
        decide
      have left : (listVertexArrivalRank paddedUniqueTerminalRows 2 2 + (shift 2).val)/3 =
          (listVertexArrivalRank paddedUniqueTerminalRows 3 2 + (shift 2).val)/3 := by rw [zero]; decide +kernel
      have right : (listVertexArrivalRank paddedUniqueTerminalRows 7 2 + (shift 2).val)/3 =
          (listVertexArrivalRank paddedUniqueTerminalRows 8 2 + (shift 2).val)/3 := by rw [zero]; decide +kernel
      have join : (listVertexArrivalRank paddedUniqueTerminalRows 7 2 + (shift 2).val)/3 =
          (listVertexArrivalRank paddedUniqueTerminalRows 3 2 + (shift 2).val)/3 :=
        terminalAllowed basePattern earlier left right
      rw [zero] at join
      exact (by decide +kernel : ¬ (listVertexArrivalRank paddedUniqueTerminalRows 7 2 + (0 : Fin 3).val)/3 =
        (listVertexArrivalRank paddedUniqueTerminalRows 3 2 + (0 : Fin 3).val)/3) join
    rw [shiftedListVertexPaths_occupied_count_eq_sum paddedUniqueTerminalRows (by decide) shift] at budget
    let degree (v : Fin 9) := (occurrences (fun i => (paddedUniqueTerminalRows i).toFinset) v).card
    have weighted (v : Fin 9) : shiftedVertexCopyCount (degree v) 3 0 + (if v = 2 then 1 else 0) ≤
        shiftedVertexCopyCount (degree v) 3 (shift v).val := by
      by_cases pivot : v = 2
      · subst v
        rw [ite_eq_left rfl]
        exact (by decide +kernel : ∀ t : Fin 3, t ≠ 0 → shiftedVertexCopyCount (degree 2) 3 0 + 1 ≤
          shiftedVertexCopyCount (degree 2) 3 t.val) (shift 2) nonzero
      · rw [ite_eq_right pivot, Nat.add_zero, shiftedVertexCopyCount_eq_base_add (by decide) (shift v)]
        omega
    have base : ∑ v : Fin 9, (shiftedVertexCopyCount (degree v) 3 0 + (if v = 2 then 1 else 0)) = 10 := by
      decide +kernel
    have lower : (10 : ℕ) ≤ ∑ v : Fin 9, shiftedVertexCopyCount (degree v) 3 (shift v).val := by
      rw [← base]
      exact sum_le_sum fun v _ => weighted v
    exact (by decide : ¬ (10 : ℕ) ≤ 9) (lower.trans budget)

/-- The globally fitting concrete phase produces half-six-free rows. -/
theorem paddedUniqueTerminalRows_global_width_three_safe :
    HalfBridgeFree (BeforeIn (shiftedListVertexPaths paddedUniqueTerminalRows 3 (fun _ => 0))) 6 := by
  have unique {i j x y} (different : i ≠ j) (xi : x ∈ paddedUniqueTerminalRows i)
      (xj : x ∈ paddedUniqueTerminalRows j) (yi : y ∈ paddedUniqueTerminalRows i)
      (yj : y ∈ paddedUniqueTerminalRows j) : x = y := by
    have bound : ∀ a b : Fin 10, a ≠ b →
        ((paddedUniqueTerminalRows a).toFinset ∩ (paddedUniqueTerminalRows b).toFinset).card ≤ 1 := by
      decide +kernel
    exact card_le_one_iff.mp (bound i j different)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr xi,List.mem_toFinset.mpr xj⟩)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr yi,List.mem_toFinset.mpr yj⟩)
  exact ((mem_halfSixGlobalVertexPhaseAssignments_iff paddedUniqueTerminalRows (by decide +kernel)
    paddedInput_halfFree (fun {_ _ _ _} => unique) (by decide) zeroOffsets).mp
      paddedUniqueTerminalRows_global_width_three_budget.1).2

end OnlineReachabilityPreservers.SourceAudit
