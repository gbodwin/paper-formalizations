import DirectedFlowCutGap.MeasuredChargedCompactCheck
import DirectedFlowCutGap.MeasuredCompactLinearWire

/-! The literal compact sampler with binary grid-index division charged
during canonical signature reads and compact row reconstruction. -/
namespace DirectedFlowCutGap.MeasuredChargedCompactWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource familyWithGraphOnSource_some)
open MeasuredGroupedSerializedWire (decode writeRowDraw)

private def write {n : Nat} (prepared : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let reached := match prepared.1 with
    | none => (none,prepared.2+4)
    | some family =>
      let sample := MeasuredFamilySampler.draw family trials tape
      (some sample.1,prepared.2+sample.2+4)
  match reached.1 with
  | none => (none,reached.2+4)
  | some result =>
    let written := writeRowDraw result
    (some written.1,reached.2+written.2+4)

private theorem write_value {n : Nat} {a b : Option (List (GroupedCutRows n)) × Nat}
    (same : a.1 = b.1) (trials : Nat) (tape : Bits) :
    (write a trials tape).1 = (write b trials tape).1 := by
  unfold write
  simp only [same]
  cases b.1 <;> rfl

private theorem write_fee {n : Nat} {a b : Option (List (GroupedCutRows n)) × Nat} {extra : Nat}
    (same : a.1 = b.1) (paid : a.2 ≤ b.2+extra) (trials : Nat) (tape : Bits) :
    (write a trials tape).2 ≤ (write b trials tape).2+extra := by
  unfold write
  simp only [same]
  cases b.1 <;> dsimp only <;> omega

def run (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨_,A,w,rows⟩ =>
    let finished := write (MeasuredChargedCompactCheck.run A w rows bound) trials tape
    (finished.1,ready.2+finished.2+4)

theorem run_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (run source bound trials tape).1 = (MeasuredCompactOriginalWire.run source bound trials tape).1 := by
  unfold run MeasuredCompactOriginalWire.run
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some prepared =>
    obtain ⟨n,A,w,rows⟩ := prepared
    exact write_value (MeasuredChargedCompactCheck.run_value A w rows bound) trials tape

def budget (length boundWidth trials tapeLength : Nat) : Nat :=
  MeasuredCompactOriginalWire.budget length boundWidth trials tapeLength+
    MeasuredKeyedCutCompaction.chargedBudget length (2*(length*length+1)) length

private theorem source_limits {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (same : rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w) :
    n ≤ source.length ∧ rows.length ≤ 2*(source.length*source.length+1) := by
  have dim := (MeasuredRescaleWire.unpack_fields parsed).1
  have count : rows.length = (TwoSidedGroupedDistanceCover.family A w).length := by
    simpa only [List.length_map] using congrArg List.length same
  have tails : DistancePotentialCover.sourceCount A w ≤ n := by
    unfold DistancePotentialCover.sourceCount
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have groups := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans
    ((min_le_left _ _).trans tails)
  refine ⟨dim,?_⟩
  rw [count]
  apply (TwoSidedGroupedDistanceCover.family_spec A w).2.1.trans
  gcongr
  exact groups.trans dim

theorem run_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (run source bound trials tape).2 ≤ budget source.length bound.length trials tape.length := by
  have prior := MeasuredCompactOriginalWire.run_paid source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [MeasuredCompactOriginalWire.run,missing] at prior
    simp only [run,missing]
    exact prior.trans (Nat.le_add_right _ _)
  | some entry =>
    obtain ⟨n,A,w⟩ := entry
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have width := (BinaryNaturalOperations.size_le_self n).trans dim
    have extra := (MeasuredKeyedCutCompaction.runCharged_paid rows width).trans
      (MeasuredCompactBudgets.chargedKeyed_mono dim slots (Nat.le_refl source.length))
    have localFee := write_fee (MeasuredChargedCompactCheck.run_value A w rows bound)
      (MeasuredChargedCompactCheck.run_fee A w rows bound) trials tape
    simp only [MeasuredCompactOriginalWire.run,ready] at prior
    change (familyWithGraphOnSource source).2+
      (write (MeasuredCheckedCompaction.run A w rows bound) trials tape).2+4 ≤ _ at prior
    simp only [run,ready]
    unfold budget
    omega

theorem run_valid {source bound tape rest : Bits} {n trials used fee : Nat} {A : Adjacency n}
    {w : Weights n} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (run source bound trials tape).1.bind decode = some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) :=
  MeasuredCompactOriginalWire.run_valid parsed (by simpa only [run_value] using returned)

theorem run_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((run source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simp only [run_value]
  have accepted : (MeasuredCheckedCompaction.run A w rows bound).1 = some family := by
    simpa only [MeasuredChargedCompactCheck.run_value] using checked
  exact MeasuredCompactOriginalWire.run_law_original_factor parsed prepared accepted fits trials

def runLinear (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let support := MeasuredCanonicalCompactionIO.distinct rows
    if support.1 ≤ n then
      let finished := write (MeasuredChargedCompactCheck.run A w rows bound) trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

theorem runLinear_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinear source bound trials tape).1 = (MeasuredCompactLinearWire.run source bound trials tape).1 := by
  unfold runLinear MeasuredCompactLinearWire.run
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some prepared =>
    obtain ⟨n,A,w,rows⟩ := prepared
    simp only [MeasuredCanonicalCompactionIO.distinct_value]
    split
    · exact write_value (MeasuredChargedCompactCheck.run_value A w rows bound) trials tape
    · rfl

def linearBudget (length boundWidth trials tapeLength : Nat) : Nat :=
  budget length boundWidth trials tapeLength+
    MeasuredCanonicalCompactionIO.distinctBudget length (2*(length*length+1)) length

theorem runLinear_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinear source bound trials tape).2 ≤ linearBudget source.length bound.length trials tape.length := by
  have full := run_paid source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [run,missing] at full
    simp only [runLinear,missing]
    exact full.trans (Nat.le_add_right _ _)
  | some entry =>
    obtain ⟨n,A,w⟩ := entry
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have width := (BinaryNaturalOperations.size_le_self n).trans dim
    have support := (MeasuredCanonicalCompactionIO.distinct_paid rows width).trans
      (MeasuredCompactBudgets.chargedDistinct_mono dim slots (Nat.le_refl source.length))
    simp only [run,ready] at full
    simp only [runLinear,ready]
    unfold linearBudget
    split <;> omega

theorem runLinear_family {source bound tape frame : Bits} {n trials : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runLinear source bound trials tape).1 = some frame) :
    ∃ rows family : List (GroupedCutRows n),
      (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩ ∧
      (MeasuredChargedCompactCheck.run A w rows bound).1 = some family ∧
      0 < family.length ∧ family.length ≤ 2*n := by
  simpa only [MeasuredChargedCompactCheck.run_value] using
    MeasuredCompactLinearWire.runLinear_family parsed (by simpa only [runLinear_value] using returned)

theorem runLinear_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((runLinear source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simp only [runLinear_value]
  exact MeasuredCompactLinearWire.run_law_original_factor parsed prepared
    (by simpa only [MeasuredChargedCompactCheck.run_value] using checked) support fits trials

end DirectedFlowCutGap.MeasuredChargedCompactWire
