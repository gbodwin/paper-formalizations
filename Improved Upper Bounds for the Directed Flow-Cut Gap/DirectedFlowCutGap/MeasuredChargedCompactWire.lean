import DirectedFlowCutGap.MeasuredChargedCompactCheck
import DirectedFlowCutGap.MeasuredCompactLinearWire
import DirectedFlowCutGap.PhysicalCutSelection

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

private def indexed (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let support := if linear then MeasuredCanonicalCompactionIO.distinct rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runWithMeasuredMarginal A w rows bound
      let finished := write accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

def runWithMeasuredMarginal (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  indexed source bound trials tape false

def runLinearWithMeasuredMarginal (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  indexed source bound trials tape true

theorem runWithMeasuredMarginal_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithMeasuredMarginal source bound trials tape).1 = (run source bound trials tape).1 := by
  unfold runWithMeasuredMarginal indexed run
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w,rows⟩ := parsed
    simpa only [Bool.false_eq_true,ite_false,Nat.zero_le,ite_true] using
      write_value (MeasuredChargedCompactCheck.runWithMeasuredMarginal_value A w rows bound) trials tape

theorem runLinearWithMeasuredMarginal_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithMeasuredMarginal source bound trials tape).1 = (runLinear source bound trials tape).1 := by
  unfold runLinearWithMeasuredMarginal indexed runLinear
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w,rows⟩ := parsed
    simp only [ite_true]
    split
    · exact write_value (MeasuredChargedCompactCheck.runWithMeasuredMarginal_value A w rows bound) trials tape
    · rfl

private def sampleCap (slots trialWidth tapeLength : Nat) : Nat :=
  MeasuredFamilySampler.tapeBudget (2*slots) trialWidth tapeLength

private def frameCap (n slots trialWidth tapeLength : Nat) : Nat :=
  MeasuredGroupedCutMask.maskBudget n+
    MeasuredGroupedDrawFrame.budget n (sampleCap slots trialWidth tapeLength+tapeLength)

private def writeBudget (n slots width trialWidth tapeLength : Nat) : Nat :=
  MeasuredChargedCompactCheck.budget n slots width+MeasuredGroupedAllowance.gridBudget n width+
    sampleCap slots trialWidth tapeLength+frameCap n slots trialWidth tapeLength+12

private theorem frameCap_mono {n m l k : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (trialWidth tapeLength : Nat) :
    frameCap n l trialWidth tapeLength ≤ frameCap m k trialWidth tapeLength := by
  have sampled := MeasuredFamilySampler.tapeBudget_mono (Nat.mul_le_mul_left 2 slots) trialWidth tapeLength
  have mask := MeasuredGroupedCutMask.maskBudget_mono dim
  let numberBudget (x : Nat) := 16*(x+1)^2+4*x+6
  have framed : MeasuredGroupedDrawFrame.budget n (sampleCap l trialWidth tapeLength+tapeLength) ≤
      MeasuredGroupedDrawFrame.budget m (sampleCap k trialWidth tapeLength+tapeLength) := by
    change 3*numberBudget n+n*(4*n+6)+4*n+24+numberBudget n+
        2*numberBudget (sampleCap l trialWidth tapeLength+tapeLength)+6 ≤
      3*numberBudget m+m*(4*m+6)+4*m+24+numberBudget m+
        2*numberBudget (sampleCap k trialWidth tapeLength+tapeLength)+6
    unfold numberBudget sampleCap
    gcongr
  exact Nat.add_le_add mask framed

private theorem writeBudget_mono {n m l k width : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (trialWidth tapeLength : Nat) :
    writeBudget n l width trialWidth tapeLength ≤ writeBudget m k width trialWidth tapeLength := by
  have compact := MeasuredCompactBudgets.chargedKeyed_mono dim slots (Nat.le_refl width)
  have checked := MeasuredGroupedAllowance.budget_mono (width := 2*width+1) dim (Nat.mul_le_mul_left 2 slots)
  have sampled := MeasuredFamilySampler.tapeBudget_mono (Nat.mul_le_mul_left 2 slots) trialWidth tapeLength
  have framed := frameCap_mono dim slots trialWidth tapeLength
  unfold writeBudget MeasuredChargedCompactCheck.budget MeasuredGroupedAllowance.gridBudget
  unfold sampleCap
  gcongr

private theorem write_of_prepared_paid {n : Nat} (A : Adjacency n) (w : Weights n)
    (rows : List (GroupedCutRows n)) (bound : Bits) (trials : Nat) (tape : Bits)
    (prepared : Option (List (GroupedCutRows n)) × Nat) {prepBound : Nat}
    (same : rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (sameRows : prepared.1 = (MeasuredCheckedCompaction.run A w rows bound).1)
    (prepFee : prepared.2 ≤ prepBound) :
    (write prepared trials tape).2 ≤ prepBound+sampleCap rows.length trials.size tape.length+
      frameCap n rows.length trials.size tape.length+12 := by
  unfold write
  dsimp only
  cases returned : prepared.1 with
  | none =>
    change prepared.2+4+4 ≤ _
    omega
  | some family =>
    have checked : (MeasuredCheckedCompaction.run A w rows bound).1 = some family :=
      sameRows.symm.trans returned
    have horizon := (MeasuredCheckedCompaction.run_spec A w rows bound same checked).2.1
    have short : family.length ≤ 2*rows.length := by
      rw [← same] at horizon
      exact horizon.trans (Nat.mul_le_mul_left _ ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..)))
    let sample := MeasuredFamilySampler.draw family trials tape
    let cap := sampleCap rows.length trials.size tape.length
    have drawFee : sample.2 ≤ cap := (MeasuredFamilySampler.draw_paid_by_tape family trials tape).trans
      (MeasuredFamilySampler.tapeBudget_mono short trials.size tape.length)
    have widths (cut : Option (GroupedCutRows n)) (fee : Nat) (rest : Bits) (used : Nat)
        (observed : sample.1 = some ((cut,fee),(rest,used))) :
        fee.size ≤ cap+tape.length ∧ used.size ≤ cap+tape.length := by
      have exactFee := MeasuredFamilySampler.draw_complete_fee family trials tape observed
      have feeBound := exactFee ▸ drawFee
      obtain ⟨_,usedBound⟩ := GroupedDrawTransfer.draw_trace family trials tape observed
      exact ⟨(BinaryNaturalOperations.size_le_self fee).trans (feeBound.trans (Nat.le_add_right _ _)),
        (BinaryNaturalOperations.size_le_self used).trans (usedBound.trans (Nat.le_add_left _ _))⟩
    have frame := MeasuredGroupedSerializedWire.writeRowDraw_paid sample.1 (vertices := n) le_rfl widths
    change prepared.2+sample.2+4+(writeRowDraw sample.1).2+4 ≤ _
    change (writeRowDraw sample.1).2 ≤ frameCap n rows.length trials.size tape.length+4 at frame
    change _ ≤ prepBound+cap+_+12
    omega

private theorem write_paid_by_tape {n : Nat} (A : Adjacency n) (w : Weights n)
    (rows : List (GroupedCutRows n)) (bound : Bits) (trials : Nat) (tape : Bits) {width : Nat}
    (same : rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (dimension : n.size ≤ width) (slots : rows.length ≤ width) (word : bound.length ≤ width)
    (fields : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (write (MeasuredChargedCompactCheck.runWithMeasuredMarginal A w rows bound) trials tape).2 ≤
      writeBudget n rows.length width trials.size tape.length := by
  let prepared := MeasuredChargedCompactCheck.runWithMeasuredMarginal A w rows bound
  have prepFee : prepared.2 ≤ MeasuredChargedCompactCheck.budget n rows.length width+
      MeasuredGroupedAllowance.gridBudget n width :=
    (MeasuredChargedCompactCheck.runWithMeasuredMarginal_fee A w rows bound dimension).trans
      (Nat.add_le_add_right (MeasuredChargedCompactCheck.run_paid A w rows bound dimension slots word fields) _)
  have equal : prepared.1 = (MeasuredCheckedCompaction.run A w rows bound).1 :=
    (MeasuredChargedCompactCheck.runWithMeasuredMarginal_value A w rows bound).trans
      (MeasuredChargedCompactCheck.run_value A w rows bound)
  exact write_of_prepared_paid A w rows bound trials tape prepared same equal prepFee

def tapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  let slots := 2*(length*length+1)
  let width := slots+length+allowanceWidth+1
  MeasuredOrientedFamilyWire.familyBudget length+8+
    writeBudget length slots width trialWidth tapeLength+4

def linearTapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  tapeBudget length allowanceWidth trialWidth tapeLength+
    MeasuredCanonicalCompactionIO.distinctBudget length (2*(length*length+1)) length

theorem runWithMeasuredMarginal_paid_by_tape (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithMeasuredMarginal source bound trials tape).2 ≤
      tapeBudget source.length bound.length trials.size tape.length := by
  have prep := MeasuredOrientedFamilyWire.familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [runWithMeasuredMarginal,indexed,MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed]
    unfold tapeBudget
    dsimp only
    omega
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    obtain ⟨_,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
    let width := 2*(source.length*source.length+1)+source.length+bound.length+1
    have sourceFits : source.length ≤ width := by unfold width; omega
    have wordFits : bound.length ≤ width := by unfold width; omega
    have slotFits : rows.length ≤ width := slots.trans (by unfold width; omega)
    have dimension : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans (dim.trans sourceFits)
    have weights (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width :=
      ⟨(fields s t).1.trans sourceFits,(fields s t).2.trans sourceFits⟩
    have charged := (write_paid_by_tape A w rows bound trials tape same dimension slotFits wordFits weights).trans
      (writeBudget_mono dim slots trials.size tape.length)
    simpa [runWithMeasuredMarginal,indexed,ready,tapeBudget,width] using
      Nat.add_le_add_right (Nat.add_le_add prep charged) 4

theorem runLinearWithMeasuredMarginal_paid_by_tape (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithMeasuredMarginal source bound trials tape).2 ≤
      linearTapeBudget source.length bound.length trials.size tape.length := by
  have full := runWithMeasuredMarginal_paid_by_tape source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [runWithMeasuredMarginal,indexed,missing] at full
    simp only [runLinearWithMeasuredMarginal,indexed,missing]
    exact full.trans (Nat.le_add_right _ _)
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have width := (BinaryNaturalOperations.size_le_self n).trans dim
    have support := (MeasuredCanonicalCompactionIO.distinct_paid rows width).trans
      (MeasuredCompactBudgets.chargedDistinct_mono dim slots (Nat.le_refl source.length))
    simp only [runWithMeasuredMarginal,indexed,ready,Bool.false_eq_true,ite_false,Nat.zero_le,ite_true,Nat.add_zero] at full
    simp only [runLinearWithMeasuredMarginal,indexed,ready,ite_true]
    unfold linearTapeBudget
    split <;> omega

private def physicalIndexed (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let support := if linear then PhysicalCanonicalMask.distinct rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runPhysical A w rows bound
      let finished := write accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

def runPhysical (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  physicalIndexed source bound trials tape false

def runLinearPhysical (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  physicalIndexed source bound trials tape true

theorem runPhysical_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runPhysical source bound trials tape).1 = (run source bound trials tape).1 := by
  unfold runPhysical physicalIndexed run
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some item =>
    obtain ⟨n,A,w,rows⟩ := item
    simpa only [Bool.false_eq_true,ite_false,Nat.zero_le,ite_true] using
      write_value (MeasuredChargedCompactCheck.runPhysical_value A w rows bound) trials tape

theorem runLinearPhysical_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearPhysical source bound trials tape).1 = (runLinear source bound trials tape).1 := by
  unfold runLinearPhysical physicalIndexed runLinear
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some item =>
    obtain ⟨n,A,w,rows⟩ := item
    simp only [ite_true,PhysicalCanonicalMask.distinct_value,MeasuredCanonicalCompactionIO.distinct_value]
    split
    · exact write_value (MeasuredChargedCompactCheck.runPhysical_value A w rows bound) trials tape
    · rfl

private def physicalWriteBudget (n slots width trialWidth tapeLength : Nat) : Nat :=
  MeasuredChargedCompactCheck.physicalBudget n slots width+
    sampleCap slots trialWidth tapeLength+frameCap n slots trialWidth tapeLength+12

private theorem physicalWriteBudget_mono {n m l k width : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (trialWidth tapeLength : Nat) :
    physicalWriteBudget n l width trialWidth tapeLength ≤ physicalWriteBudget m k width trialWidth tapeLength := by
  have compact := MeasuredCompactBudgets.physicalKeyed_mono dim slots (Nat.le_refl width)
  have checked := MeasuredGroupedAllowance.physicalBudget_mono (width := 2*width+1) dim (Nat.mul_le_mul_left 2 slots)
  have sampled := MeasuredFamilySampler.tapeBudget_mono (Nat.mul_le_mul_left 2 slots) trialWidth tapeLength
  have framed := frameCap_mono dim slots trialWidth tapeLength
  unfold physicalWriteBudget sampleCap MeasuredChargedCompactCheck.physicalBudget
  gcongr

def physicalTapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  let slots := 2*(length*length+1)
  let width := slots+length+allowanceWidth+1
  MeasuredOrientedFamilyWire.familyBudget length+8+
    physicalWriteBudget length slots width trialWidth tapeLength+4

def linearPhysicalTapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  physicalTapeBudget length allowanceWidth trialWidth tapeLength+
    PhysicalCanonicalMask.distinctBudget length (2*(length*length+1))

theorem runPhysical_paid_by_tape (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runPhysical source bound trials tape).2 ≤ physicalTapeBudget source.length bound.length trials.size tape.length := by
  have prep := MeasuredOrientedFamilyWire.familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [runPhysical,physicalIndexed,MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed]
    unfold physicalTapeBudget
    dsimp only
    omega
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    obtain ⟨_,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
    let width := 2*(source.length*source.length+1)+source.length+bound.length+1
    have sourceFits : source.length ≤ width := by unfold width; omega
    have wordFits : bound.length ≤ width := by unfold width; omega
    have slotFits : rows.length ≤ width := slots.trans (by unfold width; omega)
    have dimension : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans (dim.trans sourceFits)
    have weights (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width :=
      ⟨(fields s t).1.trans sourceFits,(fields s t).2.trans sourceFits⟩
    let accepted := MeasuredChargedCompactCheck.runPhysical A w rows bound
    have acceptedFee : accepted.2 ≤ MeasuredChargedCompactCheck.physicalBudget n rows.length width :=
      MeasuredChargedCompactCheck.runPhysical_paid A w rows bound dimension slotFits wordFits weights
    have acceptedRows : accepted.1 = (MeasuredCheckedCompaction.run A w rows bound).1 :=
      (MeasuredChargedCompactCheck.runPhysical_value A w rows bound).trans
        (MeasuredChargedCompactCheck.run_value A w rows bound)
    have writePaid := (write_of_prepared_paid A w rows bound trials tape accepted same acceptedRows acceptedFee).trans
      (physicalWriteBudget_mono (width := width) dim slots trials.size tape.length)
    simpa [runPhysical,physicalIndexed,ready,physicalTapeBudget,width,accepted] using
      Nat.add_le_add_right (Nat.add_le_add prep writePaid) 4

theorem runLinearPhysical_paid_by_tape (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearPhysical source bound trials tape).2 ≤
      linearPhysicalTapeBudget source.length bound.length trials.size tape.length := by
  have full := runPhysical_paid_by_tape source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [runPhysical,physicalIndexed,missing] at full
    simp only [runLinearPhysical,physicalIndexed,missing]
    exact full.trans (Nat.le_add_right _ _)
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have support := (PhysicalCanonicalMask.distinct_paid rows).trans (MeasuredCompactBudgets.physicalDistinct_mono dim slots)
    simp only [runPhysical,physicalIndexed,ready,Bool.false_eq_true,ite_false,Nat.zero_le,ite_true,Nat.add_zero] at full
    simp only [runLinearPhysical,physicalIndexed,ready,ite_true]
    unfold linearPhysicalTapeBudget
    split <;> omega

private def selectPayloadBy {n : Nat} (choose : List (GroupedCutRows n) → Nat → Bits → Bits × Nat)
    (prepared : Option (List (GroupedCutRows n)) × Nat) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  match prepared.1 with
  | none => (none,prepared.2+4)
  | some rows =>
    let finished := choose rows trials tape
    (some finished.1,prepared.2+finished.2+4)

private def selectPayload {n : Nat} (prepared : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  selectPayloadBy PhysicalCutSelection.run prepared trials tape

private def selectLazyPayload {n : Nat} (prepared : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  selectPayloadBy PhysicalCutSelection.runLazy prepared trials tape

private theorem selectLazyPayload_refines {n : Nat} (prepared : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) :
    (selectLazyPayload prepared trials tape).1 = (selectPayload prepared trials tape).1 ∧
      (selectLazyPayload prepared trials tape).2 ≤ (selectPayload prepared trials tape).2 := by
  unfold selectLazyPayload selectPayload selectPayloadBy
  cases prepared.1 with
  | none => exact ⟨rfl,le_rfl⟩
  | some family =>
    obtain ⟨same,paid⟩ := PhysicalCutSelection.runLazy_refines family trials tape
    exact ⟨congrArg some same,Nat.add_le_add_right (Nat.add_le_add_left paid _) _⟩

private theorem selectPayload_value {n : Nat} (prepared : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) :
    (selectPayload prepared trials tape).1 = (write prepared trials tape).1 := by
  unfold selectPayload selectPayloadBy write
  cases prepared.1 with
  | none => rfl
  | some rows => exact congrArg some (PhysicalCutSelection.run_value rows trials tape)

private def storedSelectionBudget (n slots width trialWidth tapeLength : Nat) : Nat :=
  MeasuredChargedCompactCheck.physicalBudget n slots width+
    PhysicalCutSelection.budget n (2*slots) trialWidth tapeLength+4

private theorem storedSelectionBudget_mono {n m l k width : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (trialWidth tapeLength : Nat) :
    storedSelectionBudget n l width trialWidth tapeLength ≤ storedSelectionBudget m k width trialWidth tapeLength := by
  have compact := MeasuredCompactBudgets.physicalKeyed_mono dim slots (Nat.le_refl width)
  have checked := MeasuredGroupedAllowance.physicalBudget_mono (width := 2*width+1) dim (Nat.mul_le_mul_left 2 slots)
  have selected := PhysicalCutSelection.budget_mono dim (Nat.mul_le_mul_left 2 slots) trialWidth tapeLength
  unfold storedSelectionBudget MeasuredChargedCompactCheck.physicalBudget
  gcongr

private theorem selectPayload_of_prepared_paid {n : Nat} (A : Adjacency n) (w : Weights n)
    (rows : List (GroupedCutRows n)) (bound : Bits) (trials : Nat) (tape : Bits)
    (checked : Option (List (GroupedCutRows n)) × Nat) {prepBound : Nat}
    (same : rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (checkedRows : checked.1 = (MeasuredCheckedCompaction.run A w rows bound).1)
    (prep : checked.2 ≤ prepBound) :
    (selectPayload checked trials tape).2 ≤
      prepBound+PhysicalCutSelection.budget n (2*rows.length) trials.size tape.length+4 := by
  unfold selectPayload selectPayloadBy
  cases returned : checked.1 with
  | none =>
    change checked.2+4 ≤ _
    omega
  | some family =>
    have accepted : (MeasuredCheckedCompaction.run A w rows bound).1 = some family :=
      checkedRows.symm.trans returned
    have horizon := (MeasuredCheckedCompaction.run_spec A w rows bound same accepted).2.1
    have short : family.length ≤ 2*rows.length := by
      rw [← same] at horizon
      exact horizon.trans (Nat.mul_le_mul_left _ ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..)))
    have paid := (PhysicalCutSelection.run_paid family trials tape).trans
      (PhysicalCutSelection.budget_mono le_rfl short trials.size tape.length)
    exact Nat.add_le_add_right (Nat.add_le_add prep paid) 4

private theorem selectPayload_paid {n : Nat} (A : Adjacency n) (w : Weights n)
    (rows : List (GroupedCutRows n)) (bound : Bits) (trials : Nat) (tape : Bits) {width : Nat}
    (same : rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (dimension : n.size ≤ width) (slots : rows.length ≤ width) (word : bound.length ≤ width)
    (fields : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (selectPayload (MeasuredChargedCompactCheck.runPhysical A w rows bound) trials tape).2 ≤
      storedSelectionBudget n rows.length width trials.size tape.length := by
  let checked := MeasuredChargedCompactCheck.runPhysical A w rows bound
  have prep : checked.2 ≤ MeasuredChargedCompactCheck.physicalBudget n rows.length width :=
    MeasuredChargedCompactCheck.runPhysical_paid A w rows bound dimension slots word fields
  have checkedRows : checked.1 = (MeasuredCheckedCompaction.run A w rows bound).1 :=
    (MeasuredChargedCompactCheck.runPhysical_value A w rows bound).trans
      (MeasuredChargedCompactCheck.run_value A w rows bound)
  exact selectPayload_of_prepared_paid A w rows bound trials tape checked same checkedRows prep

private def indexedPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let support := if linear then PhysicalCanonicalMask.distinct rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runPhysical A w rows bound
      let finished := selectPayload accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

def runWithPhysicalSelection (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  indexedPayload source bound trials tape false

def runLinearWithPhysicalSelection (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  indexedPayload source bound trials tape true

private theorem indexedPayload_value (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (indexedPayload source bound trials tape linear).1 = (physicalIndexed source bound trials tape linear).1 := by
  unfold indexedPayload physicalIndexed
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some item =>
    obtain ⟨n,A,w,rows⟩ := item
    dsimp only
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible]
      exact selectPayload_value (MeasuredChargedCompactCheck.runPhysical A w rows bound) trials tape
    · simp only [ite_eq_right eligible]

theorem runWithPhysicalSelection_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithPhysicalSelection source bound trials tape).1 = (runPhysical source bound trials tape).1 :=
  indexedPayload_value source bound trials tape false

theorem runLinearWithPhysicalSelection_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithPhysicalSelection source bound trials tape).1 = (runLinearPhysical source bound trials tape).1 :=
  indexedPayload_value source bound trials tape true

def storedTapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  let slots := 2*(length*length+1)
  let width := slots+length+allowanceWidth+1
  MeasuredOrientedFamilyWire.familyBudget length+8+
    storedSelectionBudget length slots width trialWidth tapeLength+4

def linearStoredTapeBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  storedTapeBudget length allowanceWidth trialWidth tapeLength+
    PhysicalCanonicalMask.distinctBudget length (2*(length*length+1))

theorem runWithPhysicalSelection_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithPhysicalSelection source bound trials tape).2 ≤
      storedTapeBudget source.length bound.length trials.size tape.length := by
  have prep := MeasuredOrientedFamilyWire.familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [runWithPhysicalSelection,indexedPayload,MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed]
    unfold storedTapeBudget
    dsimp only
    omega
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    obtain ⟨_,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
    let width := 2*(source.length*source.length+1)+source.length+bound.length+1
    have sourceFits : source.length ≤ width := by unfold width; omega
    have wordFits : bound.length ≤ width := by unfold width; omega
    have slotFits : rows.length ≤ width := slots.trans (by unfold width; omega)
    have dimension : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans (dim.trans sourceFits)
    have weights (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width :=
      ⟨(fields s t).1.trans sourceFits,(fields s t).2.trans sourceFits⟩
    have selected := (selectPayload_paid A w rows bound trials tape same dimension slotFits wordFits weights).trans
      (storedSelectionBudget_mono dim slots trials.size tape.length)
    simpa [runWithPhysicalSelection,indexedPayload,ready,storedTapeBudget,width] using
      Nat.add_le_add_right (Nat.add_le_add prep selected) 4

theorem runLinearWithPhysicalSelection_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithPhysicalSelection source bound trials tape).2 ≤
      linearStoredTapeBudget source.length bound.length trials.size tape.length := by
  have full := runWithPhysicalSelection_paid source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [runWithPhysicalSelection,indexedPayload,missing] at full
    simp only [runLinearWithPhysicalSelection,indexedPayload,missing]
    exact full.trans (Nat.le_add_right _ _)
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have support := (PhysicalCanonicalMask.distinct_paid rows).trans (MeasuredCompactBudgets.physicalDistinct_mono dim slots)
    simp only [runWithPhysicalSelection,indexedPayload,ready,Bool.false_eq_true,ite_false,Nat.zero_le,ite_true,Nat.add_zero] at full
    simp only [runLinearWithPhysicalSelection,indexedPayload,ready,ite_true]
    unfold linearStoredTapeBudget
    split <;> omega

private def fieldsIndexedPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,A,w,rows⟩ =>
    let support := if linear then PhysicalCanonicalMask.distinct rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runWithStoredFields A w rows bound
      let finished := selectPayload accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

def runWithStoredGraph (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  fieldsIndexedPayload source bound trials tape false

def runLinearWithStoredGraph (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  fieldsIndexedPayload source bound trials tape true

private theorem fieldsIndexedPayload_value (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (fieldsIndexedPayload source bound trials tape linear).1 = (indexedPayload source bound trials tape linear).1 := by
  unfold fieldsIndexedPayload indexedPayload
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some item =>
    obtain ⟨n,A,w,rows⟩ := item
    dsimp only
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible]
      rw [selectPayload_value,selectPayload_value]
      exact write_value (MeasuredChargedCompactCheck.runWithStoredFields_value A w rows bound) trials tape
    · simp only [ite_eq_right eligible]

theorem runWithStoredGraph_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredGraph source bound trials tape).1 = (runWithPhysicalSelection source bound trials tape).1 :=
  fieldsIndexedPayload_value source bound trials tape false

theorem runLinearWithStoredGraph_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredGraph source bound trials tape).1 = (runLinearWithPhysicalSelection source bound trials tape).1 :=
  fieldsIndexedPayload_value source bound trials tape true

private def fieldSelectionBudget (n slots width trialWidth tapeLength : Nat) : Nat :=
  MeasuredChargedCompactCheck.storedFieldsBudget n slots width+
    PhysicalCutSelection.budget n (2*slots) trialWidth tapeLength+4

private theorem fieldSelectionBudget_mono {n m l k width : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (trialWidth tapeLength : Nat) :
    fieldSelectionBudget n l width trialWidth tapeLength ≤ fieldSelectionBudget m k width trialWidth tapeLength := by
  have compact := MeasuredCompactBudgets.physicalKeyed_mono dim slots (Nat.le_refl width)
  have checked := MeasuredGroupedAllowance.storedFieldsBudget_mono (width := 2*width+1) dim (Nat.mul_le_mul_left 2 slots)
  have selected := PhysicalCutSelection.budget_mono dim (Nat.mul_le_mul_left 2 slots) trialWidth tapeLength
  unfold fieldSelectionBudget MeasuredChargedCompactCheck.storedFieldsBudget
  gcongr

def storedGraphBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  let slots := 2*(length*length+1)
  let width := slots+length+allowanceWidth+1
  MeasuredOrientedFamilyWire.familyBudget length+8+
    fieldSelectionBudget length slots width trialWidth tapeLength+4

def linearStoredGraphBudget (length allowanceWidth trialWidth tapeLength : Nat) : Nat :=
  storedGraphBudget length allowanceWidth trialWidth tapeLength+
    PhysicalCanonicalMask.distinctBudget length (2*(length*length+1))

theorem runWithStoredGraph_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredGraph source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length := by
  have prep := MeasuredOrientedFamilyWire.familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [runWithStoredGraph,fieldsIndexedPayload,MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed]
    unfold storedGraphBudget
    dsimp only
    omega
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    obtain ⟨_,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
    let width := 2*(source.length*source.length+1)+source.length+bound.length+1
    have sourceFits : source.length ≤ width := by unfold width; omega
    have wordFits : bound.length ≤ width := by unfold width; omega
    have slotFits : rows.length ≤ width := slots.trans (by unfold width; omega)
    have dimension : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans (dim.trans sourceFits)
    have weights (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width :=
      ⟨(fields s t).1.trans sourceFits,(fields s t).2.trans sourceFits⟩
    let accepted := MeasuredChargedCompactCheck.runWithStoredFields A w rows bound
    have acceptedFee : accepted.2 ≤ MeasuredChargedCompactCheck.storedFieldsBudget n rows.length width :=
      MeasuredChargedCompactCheck.runWithStoredFields_paid A w rows bound dimension slotFits wordFits weights
    have acceptedRows : accepted.1 = (MeasuredCheckedCompaction.run A w rows bound).1 :=
      (MeasuredChargedCompactCheck.runWithStoredFields_value A w rows bound).trans
        ((MeasuredChargedCompactCheck.runPhysical_value A w rows bound).trans
          (MeasuredChargedCompactCheck.run_value A w rows bound))
    have selected := (selectPayload_of_prepared_paid A w rows bound trials tape accepted same acceptedRows acceptedFee).trans
      (fieldSelectionBudget_mono (width := width) dim slots trials.size tape.length)
    simpa [runWithStoredGraph,fieldsIndexedPayload,ready,storedGraphBudget,width,accepted] using
      Nat.add_le_add_right (Nat.add_le_add prep selected) 4

theorem runLinearWithStoredGraph_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredGraph source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length := by
  have full := runWithStoredGraph_paid source bound trials tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have missing := MeasuredOrientedFamilyWire.familyWithGraphOnSource_none parsed
    simp only [runWithStoredGraph,fieldsIndexedPayload,missing] at full
    simp only [runLinearWithStoredGraph,fieldsIndexedPayload,missing]
    exact full.trans (Nat.le_add_right _ _)
  | some item =>
    obtain ⟨n,A,w⟩ := item
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,slots⟩ := source_limits parsed same
    have support := (PhysicalCanonicalMask.distinct_paid rows).trans (MeasuredCompactBudgets.physicalDistinct_mono dim slots)
    simp only [runWithStoredGraph,fieldsIndexedPayload,ready,Bool.false_eq_true,ite_false,Nat.zero_le,ite_true,Nat.add_zero] at full
    simp only [runLinearWithStoredGraph,fieldsIndexedPayload,ready,ite_true]
    unfold linearStoredGraphBudget
    split <;> omega

private theorem selectPayload_refines {n : Nat} (left right : Option (List (GroupedCutRows n)) × Nat)
    (trials : Nat) (tape : Bits) (same : left.1 = right.1) (paid : left.2 ≤ right.2) :
    (selectPayload left trials tape).1 = (selectPayload right trials tape).1 ∧
      (selectPayload left trials tape).2 ≤ (selectPayload right trials tape).2 := by
  unfold selectPayload selectPayloadBy
  rw [same]
  cases right.1 with
  | none => exact ⟨rfl,Nat.add_le_add_right paid 4⟩
  | some rows => exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right paid _) 4⟩

private def flatFieldsPayloadFrom (ready : Option MeasuredOrientedFamilyWire.FlatFamily × Nat)
    (bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) : Option Bits × Nat :=
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,graph,rows⟩ =>
    let support := if linear then PhysicalCanonicalMask.distinct rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runWithFlatFields graph.adjacency graph.flat rows bound
      let finished := selectPayload accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

private def flatFieldsIndexedPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  flatFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithFlatOnSource source) bound trials tape linear

private theorem flatFieldsIndexedPayload_refines (source bound : Bits) (trials : Nat) (tape : Bits)
    (linear : Bool) :
    (flatFieldsIndexedPayload source bound trials tape linear).1 =
      (fieldsIndexedPayload source bound trials tape linear).1 ∧
    (flatFieldsIndexedPayload source bound trials tape linear).2 ≤
      (fieldsIndexedPayload source bound trials tape linear).2 := by
  unfold flatFieldsIndexedPayload flatFieldsPayloadFrom fieldsIndexedPayload
  rw [← MeasuredOrientedFamilyWire.familyWithFlatOnSource_refines source]
  dsimp only
  cases (MeasuredOrientedFamilyWire.familyWithFlatOnSource source).1 with
  | none => exact ⟨rfl,le_rfl⟩
  | some item =>
    obtain ⟨n,graph,rows⟩ := item
    simp only [Option.map_some]
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible]
      obtain ⟨same,paid⟩ := MeasuredChargedCompactCheck.runWithFlatFields_refines graph.adjacency graph.matrix rows bound
      rw [graph.flat_eq] at same paid
      obtain ⟨frame,fee⟩ := selectPayload_refines _ _ trials tape same paid
      exact ⟨frame,Nat.add_le_add_right (Nat.add_le_add_left fee _) _⟩
    · simp only [ite_eq_right eligible,true_and,le_rfl]

/-- Use the original flat fraction vector for graph field packing. -/
def runWithFlatGraph (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  flatFieldsIndexedPayload source bound trials tape false

def runLinearWithFlatGraph (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  flatFieldsIndexedPayload source bound trials tape true

theorem runWithFlatGraph_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithFlatGraph source bound trials tape).1 = (runWithStoredGraph source bound trials tape).1 ∧
      (runWithFlatGraph source bound trials tape).2 ≤ (runWithStoredGraph source bound trials tape).2 :=
  flatFieldsIndexedPayload_refines source bound trials tape false

theorem runLinearWithFlatGraph_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithFlatGraph source bound trials tape).1 = (runLinearWithStoredGraph source bound trials tape).1 ∧
      (runLinearWithFlatGraph source bound trials tape).2 ≤ (runLinearWithStoredGraph source bound trials tape).2 :=
  flatFieldsIndexedPayload_refines source bound trials tape true

theorem runWithFlatGraph_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithFlatGraph source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length :=
  (runWithFlatGraph_refines source bound trials tape).2.trans (runWithStoredGraph_paid source bound trials tape)

theorem runLinearWithFlatGraph_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithFlatGraph source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length :=
  (runLinearWithFlatGraph_refines source bound trials tape).2.trans (runLinearWithStoredGraph_paid source bound trials tape)

private theorem flatFieldsPayloadFrom_refines (left right : Option MeasuredOrientedFamilyWire.FlatFamily × Nat)
    (bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) {extra : Nat}
    (same : left.1 = right.1) (paid : left.2 ≤ right.2+extra) :
    (flatFieldsPayloadFrom left bound trials tape linear).1 = (flatFieldsPayloadFrom right bound trials tape linear).1 ∧
      (flatFieldsPayloadFrom left bound trials tape linear).2 ≤
        (flatFieldsPayloadFrom right bound trials tape linear).2+extra := by
  unfold flatFieldsPayloadFrom
  rw [same]
  cases right.1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some item =>
    obtain ⟨n,graph,rows⟩ := item
    dsimp only
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible,true_and]
      omega
    · simp only [ite_eq_right eligible,true_and]
      omega

private def storedDistancePayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  flatFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithStoredDistancesOnSource source) bound trials tape linear

private theorem storedDistancePayload_refines (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (storedDistancePayload source bound trials tape linear).1 = (flatFieldsIndexedPayload source bound trials tape linear).1 ∧
      (storedDistancePayload source bound trials tape linear).2 ≤ (flatFieldsIndexedPayload source bound trials tape linear).2+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length := by
  obtain ⟨same,paid⟩ := MeasuredOrientedFamilyWire.familyWithStoredDistancesOnSource_refines source
  exact flatFieldsPayloadFrom_refines _ _ bound trials tape linear same paid

/-- Retain physical graph reads during the shortest-walk preparation and
through marginal checking and selection in the compact literal sampler. -/
def runWithStoredDistances (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  storedDistancePayload source bound trials tape false

def runLinearWithStoredDistances (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  storedDistancePayload source bound trials tape true

theorem runWithStoredDistances_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredDistances source bound trials tape).1 = (runWithFlatGraph source bound trials tape).1 ∧
      (runWithStoredDistances source bound trials tape).2 ≤ (runWithFlatGraph source bound trials tape).2+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  storedDistancePayload_refines source bound trials tape false

theorem runLinearWithStoredDistances_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredDistances source bound trials tape).1 = (runLinearWithFlatGraph source bound trials tape).1 ∧
      (runLinearWithStoredDistances source bound trials tape).2 ≤ (runLinearWithFlatGraph source bound trials tape).2+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  storedDistancePayload_refines source bound trials tape true

theorem runWithStoredDistances_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredDistances source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runWithStoredDistances_refines source bound trials tape).2.trans
    (Nat.add_le_add_right (runWithFlatGraph_paid source bound trials tape) _)

theorem runLinearWithStoredDistances_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredDistances source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runLinearWithStoredDistances_refines source bound trials tape).2.trans
    (Nat.add_le_add_right (runLinearWithFlatGraph_paid source bound trials tape) _)

private def sharedFieldsPayloadFrom (ready : Option (Σ n, MeasuredOrientedFamilyWire.SharedFamily n) × Nat)
    (bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool)
    (select : {n : Nat} → Option (List (GroupedCutRows n)) × Nat → Nat → Bits → Option Bits × Nat := @selectPayload) :
    Option Bits × Nat :=
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,data⟩ =>
    let support := if linear then PhysicalCanonicalMask.distinct data.rows else (0,0)
    if support.1 ≤ n then
      let accepted := MeasuredChargedCompactCheck.runWithReadyFields data.fields data.rows bound
      let finished := select accepted trials tape
      (finished.1,ready.2+support.2+finished.2+4)
    else (none,ready.2+support.2+4)

private def sharedFieldsPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  sharedFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithSharedFieldsOnSource source) bound trials tape linear

private theorem sharedFieldsPayload_refines (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (sharedFieldsPayload source bound trials tape linear).1 = (storedDistancePayload source bound trials tape linear).1 ∧
    (sharedFieldsPayload source bound trials tape linear).2 ≤ (storedDistancePayload source bound trials tape linear).2 := by
  unfold sharedFieldsPayload sharedFieldsPayloadFrom storedDistancePayload flatFieldsPayloadFrom
  rw [← MeasuredOrientedFamilyWire.familyWithSharedFieldsOnSource_refines source]
  dsimp only
  cases (MeasuredOrientedFamilyWire.familyWithSharedFieldsOnSource source).1 with
  | none => exact ⟨rfl,le_rfl⟩
  | some item =>
    obtain ⟨n,data⟩ := item
    simp only [Option.map_some]
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct data.rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible,data.fields_eq]
      obtain ⟨same,paid⟩ := MeasuredChargedCompactCheck.runWithReadyFields_refines data.graph.adjacency
        data.graph.flat data.rows bound
      obtain ⟨frame,fee⟩ := selectPayload_refines _ _ trials tape same paid
      exact ⟨frame,Nat.add_le_add_right (Nat.add_le_add_left fee _) _⟩
    · simp only [ite_eq_right eligible,true_and,le_rfl]

/-- Reuse the graph-field bank from the distance table for the reached
marginal test. The family, selection and optional frame are unchanged. -/
def runWithSharedGraphFields (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  sharedFieldsPayload source bound trials tape false

def runLinearWithSharedGraphFields (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  sharedFieldsPayload source bound trials tape true

theorem runWithSharedGraphFields_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithSharedGraphFields source bound trials tape).1 = (runWithStoredDistances source bound trials tape).1 ∧
      (runWithSharedGraphFields source bound trials tape).2 ≤ (runWithStoredDistances source bound trials tape).2 :=
  sharedFieldsPayload_refines source bound trials tape false

theorem runLinearWithSharedGraphFields_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithSharedGraphFields source bound trials tape).1 = (runLinearWithStoredDistances source bound trials tape).1 ∧
      (runLinearWithSharedGraphFields source bound trials tape).2 ≤ (runLinearWithStoredDistances source bound trials tape).2 :=
  sharedFieldsPayload_refines source bound trials tape true

theorem runWithSharedGraphFields_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithSharedGraphFields source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runWithSharedGraphFields_refines source bound trials tape).2.trans (runWithStoredDistances_paid source bound trials tape)

theorem runLinearWithSharedGraphFields_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithSharedGraphFields source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runLinearWithSharedGraphFields_refines source bound trials tape).2.trans
    (runLinearWithStoredDistances_paid source bound trials tape)

private theorem sharedFieldsPayloadFrom_refines (left right : Option (Σ n, MeasuredOrientedFamilyWire.SharedFamily n) × Nat)
    (bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) {extra : Nat}
    (same : left.1 = right.1) (paid : left.2 ≤ right.2+extra) :
    (sharedFieldsPayloadFrom left bound trials tape linear).1 = (sharedFieldsPayloadFrom right bound trials tape linear).1 ∧
      (sharedFieldsPayloadFrom left bound trials tape linear).2 ≤ (sharedFieldsPayloadFrom right bound trials tape linear).2+extra := by
  unfold sharedFieldsPayloadFrom
  rw [same]
  cases right.1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some item =>
    obtain ⟨n,data⟩ := item
    dsimp only
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct data.rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible,true_and]
      omega
    · simp only [ite_eq_right eligible,true_and]
      omega

private def retainedGroupsPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  sharedFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithRetainedGroupsOnSource source) bound trials tape linear

private theorem retainedGroupsPayload_refines (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (retainedGroupsPayload source bound trials tape linear).1 = (sharedFieldsPayload source bound trials tape linear).1 ∧
      (retainedGroupsPayload source bound trials tape linear).2 ≤ (sharedFieldsPayload source bound trials tape linear).2 := by
  obtain ⟨same,paid⟩ := MeasuredOrientedFamilyWire.familyWithRetainedGroupsOnSource_refines source
  simpa only [Nat.add_zero,retainedGroupsPayload,sharedFieldsPayload] using sharedFieldsPayloadFrom_refines _ _ bound trials tape linear same
    (extra := 0) (paid.trans (Nat.le_add_right _ _))

/-- Use the selected threshold groups already measured during orientation. -/
def runWithRetainedGroups (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  retainedGroupsPayload source bound trials tape false

def runLinearWithRetainedGroups (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  retainedGroupsPayload source bound trials tape true

theorem runWithRetainedGroups_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithRetainedGroups source bound trials tape).1 = (runWithSharedGraphFields source bound trials tape).1 ∧
      (runWithRetainedGroups source bound trials tape).2 ≤ (runWithSharedGraphFields source bound trials tape).2 :=
  retainedGroupsPayload_refines source bound trials tape false

theorem runLinearWithRetainedGroups_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithRetainedGroups source bound trials tape).1 = (runLinearWithSharedGraphFields source bound trials tape).1 ∧
      (runLinearWithRetainedGroups source bound trials tape).2 ≤ (runLinearWithSharedGraphFields source bound trials tape).2 :=
  retainedGroupsPayload_refines source bound trials tape true

theorem runWithRetainedGroups_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithRetainedGroups source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runWithRetainedGroups_refines source bound trials tape).2.trans (runWithSharedGraphFields_paid source bound trials tape)

theorem runLinearWithRetainedGroups_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithRetainedGroups source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length :=
  (runLinearWithRetainedGroups_refines source bound trials tape).2.trans
    (runLinearWithSharedGraphFields_paid source bound trials tape)

private def storedEntriesPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  sharedFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithStoredEntriesOnSource source) bound trials tape linear

private theorem storedEntriesPayload_refines (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (storedEntriesPayload source bound trials tape linear).1 = (retainedGroupsPayload source bound trials tape linear).1 ∧
      (storedEntriesPayload source bound trials tape linear).2 ≤ (retainedGroupsPayload source bound trials tape linear).2+
        MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length := by
  obtain ⟨same,paid⟩ := MeasuredOrientedFamilyWire.familyWithStoredEntriesOnSource_refines source
  exact sharedFieldsPayloadFrom_refines _ _ bound trials tape linear same paid

/-- Read the threshold and clipped coordinates from the addressed bank
through family construction and the checked compact literal pipeline. -/
def runWithStoredEntries (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  storedEntriesPayload source bound trials tape false

def runLinearWithStoredEntries (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  storedEntriesPayload source bound trials tape true

theorem runWithStoredEntries_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredEntries source bound trials tape).1 = (runWithRetainedGroups source bound trials tape).1 ∧
      (runWithStoredEntries source bound trials tape).2 ≤ (runWithRetainedGroups source bound trials tape).2+
        MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length :=
  storedEntriesPayload_refines source bound trials tape false

theorem runLinearWithStoredEntries_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredEntries source bound trials tape).1 = (runLinearWithRetainedGroups source bound trials tape).1 ∧
      (runLinearWithStoredEntries source bound trials tape).2 ≤ (runLinearWithRetainedGroups source bound trials tape).2+
        MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length :=
  storedEntriesPayload_refines source bound trials tape true

/-- The original decoded validity and fair-tape theorems apply to this
entry by frame equality on every individual tape. -/
theorem runWithStoredEntries_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredEntries source bound trials tape).1 = (run source bound trials tape).1 := by
  rw [(runWithStoredEntries_refines source bound trials tape).1,(runWithRetainedGroups_refines source bound trials tape).1,
    (runWithSharedGraphFields_refines source bound trials tape).1,(runWithStoredDistances_refines source bound trials tape).1,
    (runWithFlatGraph_refines source bound trials tape).1,runWithStoredGraph_value,runWithPhysicalSelection_value,runPhysical_value]

theorem runLinearWithStoredEntries_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredEntries source bound trials tape).1 = (runLinear source bound trials tape).1 := by
  rw [(runLinearWithStoredEntries_refines source bound trials tape).1,
    (runLinearWithRetainedGroups_refines source bound trials tape).1,
    (runLinearWithSharedGraphFields_refines source bound trials tape).1,
    (runLinearWithStoredDistances_refines source bound trials tape).1,(runLinearWithFlatGraph_refines source bound trials tape).1,
    runLinearWithStoredGraph_value,runLinearWithPhysicalSelection_value,runLinearPhysical_value]

theorem runWithStoredEntries_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithStoredEntries source bound trials tape).2 ≤
      storedGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length+
          MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length :=
  (runWithStoredEntries_refines source bound trials tape).2.trans
    (Nat.add_le_add_right (runWithRetainedGroups_paid source bound trials tape) _)

theorem runLinearWithStoredEntries_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithStoredEntries source bound trials tape).2 ≤
      linearStoredGraphBudget source.length bound.length trials.size tape.length+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length+
          MeasuredOrientedFamilyWire.storedEntrySourceOverhead source.length :=
  (runLinearWithStoredEntries_refines source bound trials tape).2.trans
    (Nat.add_le_add_right (runLinearWithRetainedGroups_paid source bound trials tape) _)

private def lazySelectionPayload (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    Option Bits × Nat :=
  sharedFieldsPayloadFrom (MeasuredOrientedFamilyWire.familyWithStoredEntriesOnSource source)
    bound trials tape linear (@selectLazyPayload)

private theorem lazySelectionPayload_refines (source bound : Bits) (trials : Nat) (tape : Bits) (linear : Bool) :
    (lazySelectionPayload source bound trials tape linear).1 = (storedEntriesPayload source bound trials tape linear).1 ∧
      (lazySelectionPayload source bound trials tape linear).2 ≤ (storedEntriesPayload source bound trials tape linear).2 := by
  unfold lazySelectionPayload storedEntriesPayload sharedFieldsPayloadFrom
  cases (MeasuredOrientedFamilyWire.familyWithStoredEntriesOnSource source).1 with
  | none => exact ⟨rfl,le_rfl⟩
  | some item =>
    obtain ⟨n,data⟩ := item
    dsimp only
    by_cases eligible : (if linear then PhysicalCanonicalMask.distinct data.rows else (0,0)).1 ≤ n
    · simp only [ite_eq_left eligible]
      obtain ⟨same,paid⟩ := selectLazyPayload_refines
        (MeasuredChargedCompactCheck.runWithReadyFields data.fields data.rows bound) trials tape
      exact ⟨same,Nat.add_le_add_right (Nat.add_le_add_left paid _) _⟩
    · simp only [ite_eq_right eligible,true_and,le_rfl]

/-- Defer encoding the addressed cut prefixes until the draw has selected
an index. The original sampler metadata is preserved on every tape. -/
def runWithLazySelection (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  lazySelectionPayload source bound trials tape false

def runLinearWithLazySelection (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  lazySelectionPayload source bound trials tape true

theorem runWithLazySelection_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runWithLazySelection source bound trials tape).1 = (runWithStoredEntries source bound trials tape).1 ∧
      (runWithLazySelection source bound trials tape).2 ≤ (runWithStoredEntries source bound trials tape).2 :=
  lazySelectionPayload_refines source bound trials tape false

theorem runLinearWithLazySelection_refines (source bound : Bits) (trials : Nat) (tape : Bits) :
    (runLinearWithLazySelection source bound trials tape).1 = (runLinearWithStoredEntries source bound trials tape).1 ∧
      (runLinearWithLazySelection source bound trials tape).2 ≤ (runLinearWithStoredEntries source bound trials tape).2 :=
  lazySelectionPayload_refines source bound trials tape true

end DirectedFlowCutGap.MeasuredChargedCompactWire
