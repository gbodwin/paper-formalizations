import OnlineReachabilityPreservers.HalfSixGlobalVertexPhases

/-! Test safe phases for families whose opposite returns stay in one vertex copy. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The normalized vertex phases that fit the vertex budget, align
opposite returns and rule out surviving terminal patterns. -/
noncomputable def halfSixAlignedVertexPhaseAssignments {n r : ℕ} (paths : Fin r → List (Fin n))
    (D : ℕ) : Finset (Fin n → Fin D) :=
  univ.filter fun shift =>
    let rank (i : Fin r) (u : Fin n) := (listVertexArrivalRank paths i u+(shift u).val)/D
    (∑ v, shiftedVertexCopyCount (occurrences (fun i => (paths i).toFinset) v).card D (shift v).val) ≤ n ∧
      RankedOppositeReturnsStayTogether paths rank ∧
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ (p.SurvivesRankedVertexBlocks rank ∧
        Function.Injective (p.copyVertices fun i u => (u,rank i u)))

/-- Among aligned phases, the finite test is exact for the label budget
and preservation of half-six exclusion. -/
theorem mem_halfSixAlignedVertexPhaseAssignments_iff {n r D : ℕ}
    (paths : Fin r → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (positive : 0 < D) (shift : Fin n → Fin D) :
    shift ∈ halfSixAlignedVertexPhaseAssignments paths D ↔
      let rank (i : Fin r) (u : Fin n) := (listVertexArrivalRank paths i u+(shift u).val)/D
      (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤ n ∧
        RankedOppositeReturnsStayTogether paths rank ∧
        HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun v => (shift v).val))) 6 := by
  simp only [halfSixAlignedVertexPhaseAssignments,mem_filter,mem_univ,true_and]
  rw [shiftedListVertexPaths_occupied_count_eq_sum paths positive shift]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro alignment
  exact (rankedListVertexPaths_halfFree_six_iff_of_aligned_opposite_returns simple half _ alignment).symm

/-- Aligned vertex phases and feasible masked row phases retain the
same fraction under the nested mean charge bound. Repeated row
intersections are allowed. -/
theorem regularization_list_output_average_half_six_of_aligned_vertex_and_row_charge
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (existsUsable : (halfSixUsableVertexPhasesIn paths L p (halfSixAlignedVertexPhaseAssignments paths D)).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 shift ∈
        halfSixUsableVertexPhasesIn paths L p (halfSixAlignedVertexPhaseAssignments paths D),
        halfSixConditionalRowCharge paths L p shift) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_usable_vertex_phase_pool paths simple
    (halfSixAlignedVertexPhaseAssignments paths D) ?_ positiveD positiveL retentionPos existsUsable chargeBudget
  intro shift member
  obtain ⟨fits,_,safe⟩ := (mem_halfSixAlignedVertexPhaseAssignments_iff paths simple half positiveD shift).mp member
  exact ⟨fits,safe⟩

/-- The aligned phase charge also gives distinct nonempty output rows. -/
theorem regularization_literal_output_average_half_six_of_aligned_vertex_and_row_charge
    {n p r D L retention : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (positiveD : 0 < D) (positiveL : 0 < L) (retentionPos : 0 < retention)
    (hn : 0 < n) (hp : 0 < p)
    (vertexMass : n ≤ ∑ i, (paths i).length) (dense : p ≤ ∑ i, (paths i).length) (pCap : p ≤ n^2)
    (existsUsable : (halfSixUsableVertexPhasesIn paths L p (halfSixAlignedVertexPhaseAssignments paths D)).Nonempty)
    (chargeBudget : let M := ∑ i, (paths i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 shift ∈
        halfSixUsableVertexPhasesIn paths L p (halfSixAlignedVertexPhaseAssignments paths D),
        halfSixConditionalRowCharge paths L p shift) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_aligned_vertex_and_row_charge paths simple
        half positiveD positiveL retentionPos existsUsable chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

private def alignedSource : Fin 11 → Fin 9 := ![4,0,0,4,0,2,2,0,1,2,3]
private def alignedTarget : Fin 11 → Fin 9 := ![3,0,0,2,2,5,6,1,2,3,4]
private def zeroPhase (_ : Fin 9) : Fin 3 := 0
private def zeroRank (i : Fin 11) (v : Fin 9) : ℕ :=
  (listVertexArrivalRank reversedPaddedTerminalRows i v+(zeroPhase v).val)/3

private instance (i : Fin 11) (x y : Fin 9) : Decidable (BeforeIn reversedPaddedTerminalRows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 20000 in
private theorem aligned_comparison : ∀ (i : Fin 11) (x y : Fin 9),
    BeforeIn reversedPaddedTerminalRows i x y →
      i ≠ 1 ∧ i ≠ 2 ∧ x = alignedSource i ∧ y = alignedTarget i := by
  decide +kernel

private theorem zeroRank_aligned : RankedOppositeReturnsStayTogether reversedPaddedTerminalRows zeroRank := by
  intro i j x y forward backward _
  obtain ⟨iOne,iTwo,source,target⟩ := aligned_comparison i x y forward
  obtain ⟨jOne,jTwo,source',target'⟩ := aligned_comparison j y x backward
  have checked : ∀ a b : Fin 11, a ≠ 1 → a ≠ 2 → b ≠ 1 → b ≠ 2 →
      alignedSource a = alignedTarget b → alignedTarget a = alignedSource b →
      zeroRank a (alignedSource a) = zeroRank b (alignedSource a) := by
    decide +kernel
  rw [source]
  exact checked i j iOne iTwo jOne jTwo (source.symm.trans target') (target.symm.trans source')

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 512 in
private theorem zeroRank_no_terminal :
    ∀ v (p : HalfSixTerminalPattern reversedPaddedTerminalRows v), ¬ p.SurvivesRankedVertexBlocks zeroRank := by
  intro v p live
  obtain ⟨rOne,rTwo,rStart,rEnd⟩ := aligned_comparison _ _ _ p.triangle.riverStep
  obtain ⟨aOne,aTwo,aStart,aEnd⟩ := aligned_comparison _ _ _ (p.triangle.arcStep 0)
  obtain ⟨bOne,bTwo,bStart,bEnd⟩ := aligned_comparison _ _ _ (p.triangle.arcStep 1)
  have triangle : ∀ r a b : Fin 11, r ≠ 1 → r ≠ 2 → a ≠ 1 → a ≠ 2 → b ≠ 1 → b ≠ 2 →
      alignedSource r = alignedSource a → alignedTarget a = alignedSource b → alignedTarget r = alignedTarget b →
      (r = 4 ∧ a = 7) ∨ r = 0 := by
    decide +kernel
  rcases triangle _ _ _ rOne rTwo aOne aTwo bOne bTwo
    (rStart.symm.trans aStart) (aEnd.symm.trans bStart) (rEnd.symm.trans bEnd) with ⟨river,first⟩ | river
  · have vertex : p.triangle.vertex 0 = 0 := by rw [rStart,river]; rfl
    have join := live.1
    rw [river,first,vertex] at join
    exact (by decide +kernel : zeroRank 4 0 ≠ zeroRank 7 0) join
  · have invalid := p.earlier
    rw [river] at invalid
    exact (Fin.not_lt_zero _ invalid)

/-- The same nine-label budget can fit when two original rows share
both endpoints in opposite order. The rows retain both directions
at the same pair of copies. -/
theorem reversedPaddedTerminalRows_aligned_budget :
    (fun _ : Fin 9 => (0 : Fin 3)) ∈ halfSixAlignedVertexPhaseAssignments reversedPaddedTerminalRows 3 ∧
      ({3,4} : Finset (Fin 9)) = (reversedPaddedTerminalRows 0).toFinset ∧
      ({3,4} : Finset (Fin 9)) = (reversedPaddedTerminalRows 10).toFinset ∧
      listVertexArrivalRank reversedPaddedTerminalRows 0 3 / 3 =
        listVertexArrivalRank reversedPaddedTerminalRows 10 3 / 3 ∧
      listVertexArrivalRank reversedPaddedTerminalRows 0 4 / 3 =
        listVertexArrivalRank reversedPaddedTerminalRows 10 4 / 3 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  change zeroPhase ∈ halfSixAlignedVertexPhaseAssignments reversedPaddedTerminalRows 3
  simp only [halfSixAlignedVertexPhaseAssignments,mem_filter,mem_univ,true_and]
  refine ⟨by decide +kernel,zeroRank_aligned,?_⟩
  exact fun v p live => zeroRank_no_terminal v p live.1

/-- The aligned phase in the repeated-intersection example keeps the
half-six cutoff. -/
theorem reversedPaddedTerminalRows_aligned_safe :
    HalfBridgeFree (BeforeIn (shiftedListVertexPaths reversedPaddedTerminalRows 3 (fun _ => 0))) 6 :=
  ((mem_halfSixAlignedVertexPhaseAssignments_iff reversedPaddedTerminalRows (by decide +kernel)
    (reversedPaddedTerminalRows_halfFree 6) (by decide) zeroPhase).mp
      reversedPaddedTerminalRows_aligned_budget.1).2.2

end OnlineReachabilityPreservers.SourceAudit
