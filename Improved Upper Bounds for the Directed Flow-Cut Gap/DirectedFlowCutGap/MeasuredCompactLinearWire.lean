import DirectedFlowCutGap.MeasuredCompactOriginalWire

/-! Check distinct support before the measured original-factor compact
wire. This branch returns only a family with at most twice the graph's
vertex count in uniform slots. -/
namespace DirectedFlowCutGap.MeasuredCompactLinearWire

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource familyWithGraphOnSource_some
  familyWithGraphOnSource_none)
open MeasuredGroupedSerializedWire (decode)

def run (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let distinct := MeasuredDistinctCutSupport.run rows
    if distinct.1 ≤ n then
      let result := MeasuredCompactRowSampler.run A w rows bound trials tape
      (result.1,ready.2+distinct.2+result.2+4)
    else (none,ready.2+distinct.2+4)

theorem run_matches {source bound tape : Bits} {n trials : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n) :
    (run source bound trials tape).1 = (MeasuredCompactOriginalWire.run source bound trials tape).1 := by
  obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
  have enough : (MeasuredDistinctCutSupport.run rows).1 ≤ n := by
    simpa [MeasuredDistinctCutSupport.run_value,same] using support
  simp [run,MeasuredCompactOriginalWire.run,ready,enough]

theorem runLinear_family {source bound tape frame : Bits} {n trials : Nat}
    {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (run source bound trials tape).1 = some frame) :
    ∃ rows family : List (GroupedCutRows n),
      (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩ ∧
      (MeasuredCheckedCompaction.run A w rows bound).1 = some family ∧
      0 < family.length ∧ family.length ≤ 2*n := by
  obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
  have enough : (MeasuredDistinctCutSupport.run rows).1 ≤ n := by
    by_contra tooMany
    simp [run,ready,tooMany] at returned
  have support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n := by
    simpa [MeasuredDistinctCutSupport.run_value,same] using enough
  cases checked : (MeasuredCheckedCompaction.run A w rows bound).1 with
  | none => simp [run,ready,enough,MeasuredCompactRowSampler.run,MeasuredCompactRowSampler.draw,checked] at returned
  | some family =>
    obtain ⟨nonempty,short,_,_⟩ := MeasuredCheckedCompaction.run_spec A w rows bound same checked
    exact ⟨rows,family,ready,checked,nonempty,short.trans (Nat.mul_le_mul_left _ support)⟩

def budget (bits boundWidth trials tapeLength : Nat) : Nat :=
  MeasuredCompactOriginalWire.budget bits boundWidth trials tapeLength+
    MeasuredDistinctCutSupport.budget bits (2*(bits*bits+1)) bits

theorem run_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (run source bound trials tape).2 ≤ budget source.length bound.length trials tape.length := by
  have full := MeasuredCompactOriginalWire.run_paid source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := familyWithGraphOnSource_none parsed
    simp only [MeasuredCompactOriginalWire.run,missing] at full
    simp only [run,missing]
    unfold budget
    omega
  | some graph =>
    obtain ⟨n,A,w⟩ := graph
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    have dim := (MeasuredRescaleWire.unpack_fields parsed).1
    have oldCount : rows.length = (TwoSidedGroupedDistanceCover.family A w).length := by
      simpa only [List.length_map] using congrArg List.length same
    have tails : DistancePotentialCover.sourceCount A w ≤ n := by
      unfold DistancePotentialCover.sourceCount
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    have groups := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans
      ((min_le_left _ _).trans tails)
    have slots : rows.length ≤ 2*(source.length*source.length+1) := by
      rw [oldCount]
      apply (TwoSidedGroupedDistanceCover.family_spec A w).2.1.trans
      gcongr
      exact groups.trans dim
    have width := (BinaryNaturalOperations.size_le_self n).trans dim
    have measured := (MeasuredDistinctCutSupport.run_paid rows width).trans
      (MeasuredCompactBudgets.distinct_mono dim slots (Nat.le_refl source.length))
    simp only [MeasuredCompactOriginalWire.run,ready] at full
    by_cases enough : (MeasuredDistinctCutSupport.run rows).1 ≤ n
    · simp only [run,ready,enough,ite_true]
      unfold budget
      omega
    · simp only [run,ready,enough,ite_false]
      unfold budget
      omega

theorem run_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredCheckedCompaction.run A w rows bound).1 = some family)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((run source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simp only [run_matches parsed support]
  exact MeasuredCompactOriginalWire.run_law_original_factor parsed prepared checked fits trials

end DirectedFlowCutGap.MeasuredCompactLinearWire
