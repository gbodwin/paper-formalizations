import DirectedFlowCutGap.MeasuredChargedCompactWire

/-! Decoded statements for the two addressed compact sampler entries, with
explicit premises for family acceptance, tape length, and original factor. -/
namespace DirectedFlowCutGap.MeasuredChargedCompactWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource)
open MeasuredGroupedSerializedWire (decode)

theorem runWithStoredEntries_valid {source bound tape rest : Bits} {n trials used fee : Nat}
    {A : Adjacency n} {w : Weights n} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) :=
  run_valid parsed (by simpa only [runWithStoredEntries_value] using returned)

theorem runLinearWithStoredEntries_family {source bound tape frame : Bits} {n trials : Nat}
    {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runLinearWithStoredEntries source bound trials tape).1 = some frame) :
    ∃ rows family : List (GroupedCutRows n),
      (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩ ∧
      (MeasuredChargedCompactCheck.run A w rows bound).1 = some family ∧
      0 < family.length ∧ family.length ≤ 2*n :=
  runLinear_family parsed (by simpa only [runLinearWithStoredEntries_value] using returned)

theorem runWithStoredEntries_law_original_factor {source bound : Bits} {n : Nat}
    {A : Adjacency n} {w : Weights n} {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((runWithStoredEntries source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simpa only [runWithStoredEntries_value] using run_law_original_factor parsed prepared checked fits trials

theorem runLinearWithStoredEntries_law_original_factor {source bound : Bits} {n : Nat}
    {A : Adjacency n} {w : Weights n} {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((runLinearWithStoredEntries source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simpa only [runLinearWithStoredEntries_value] using
    runLinear_law_original_factor parsed prepared checked support fits trials

/-- Every decoded draw retains the exact input suffix, also when an early
accepted draw succeeds on less than the worst-case tape length. -/
theorem runWithStoredEntries_trace {source bound tape rest : Bits} {n trials fee used : Nat}
    {A : Adjacency n} {w : Weights n} {result : Option (Finset (Fin n × Fin n))}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((result,fee),(rest,used))⟩) :
    rest = tape.drop used ∧ used ≤ tape.length := by
  obtain ⟨rows,prepared,_⟩ := MeasuredOrientedFamilyWire.familyWithGraphOnSource_some parsed
  rw [runWithStoredEntries_value,run_value] at returned
  cases checked : (MeasuredCheckedCompaction.run A w rows bound).1 with
  | none => simp [MeasuredCompactOriginalWire.run_decoded,prepared,MeasuredCompactRowSampler.draw,checked] at returned
  | some family =>
    rw [MeasuredCompactOriginalWire.run_ready prepared checked trials tape] at returned
    have seen : (MeasuredFamilySampler.draw (family.map GroupedCutRows.edges) trials tape).1 =
        some ((result,fee),(rest,used)) := by
      simpa only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] using Option.some.inj returned
    exact GroupedDrawTransfer.draw_trace (family.map GroupedCutRows.edges) trials tape seen

theorem runLinearWithStoredEntries_refuses_support {source bound tape : Bits} {n trials : Nat}
    {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (tooMany : n < (TwoSidedGroupedDistanceCover.family A w).dedup.length) :
    (runLinearWithStoredEntries source bound trials tape).1 = none := by
  obtain ⟨rows,prepared,same⟩ := MeasuredOrientedFamilyWire.familyWithGraphOnSource_some parsed
  have exceeds : ¬ (MeasuredDistinctCutSupport.run rows).1 ≤ n := by
    simpa only [MeasuredDistinctCutSupport.run_value,same,not_le] using tooMany
  rw [runLinearWithStoredEntries_value,runLinear_value]
  simp only [MeasuredCompactLinearWire.run,prepared,ite_eq_right exceeds]

private theorem linear_draw_as_full {source bound tape rest : Bits} {n trials fee used : Nat}
    {A : Adjacency n} {w : Weights n} {result : Option (Finset (Fin n × Fin n))}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runLinearWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((result,fee),(rest,used))⟩) :
    (runWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((result,fee),(rest,used))⟩ := by
  have eligible : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n := by
    by_contra outOfRange
    rw [runLinearWithStoredEntries_refuses_support parsed (Nat.lt_of_not_ge outOfRange)] at returned
    simp only [Option.bind_none,reduceCtorEq] at returned
  simpa only [runLinearWithStoredEntries_value,runLinear_value,MeasuredCompactLinearWire.run_matches parsed eligible,
    run_value,runWithStoredEntries_value] using returned

theorem runLinearWithStoredEntries_trace {source bound tape rest : Bits} {n trials fee used : Nat}
    {A : Adjacency n} {w : Weights n} {result : Option (Finset (Fin n × Fin n))}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runLinearWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((result,fee),(rest,used))⟩) :
    rest = tape.drop used ∧ used ≤ tape.length :=
  runWithStoredEntries_trace parsed (linear_draw_as_full parsed returned)

theorem runLinearWithStoredEntries_valid {source bound tape rest : Bits} {n trials used fee : Nat}
    {A : Adjacency n} {w : Weights n} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (runLinearWithStoredEntries source bound trials tape).1.bind decode =
      some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) :=
  runWithStoredEntries_valid parsed (linear_draw_as_full parsed returned)

/-- An accepted family and enough literal bits guarantee a decoded result.
The result records the exact unread suffix, including bounded rejection. -/
theorem runWithStoredEntries_complete {source bound tape : Bits} {n trials : Nat}
    {A : Adjacency n} {w : Weights n} {rows family : List (GroupedCutRows n)}
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (enough : trials*FairBitWords.width family.length ≤ tape.length) :
    ∃ result fee used,
      (runWithStoredEntries source bound trials tape).1.bind decode =
        some ⟨n,some ((result,fee),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width family.length := by
  have accepted : (MeasuredCheckedCompaction.run A w rows bound).1 = some family := by
    simpa only [MeasuredChargedCompactCheck.run_value] using checked
  obtain ⟨result,fee,used,ran,within⟩ := BinaryFamilySampler.choose_used
    (family.map GroupedCutRows.edges) trials tape (by simpa only [List.length_map] using enough)
  refine ⟨result,fee,used,?_,by simpa only [List.length_map] using within⟩
  rw [runWithStoredEntries_value,run_value,MeasuredCompactOriginalWire.run_ready prepared accepted trials tape,
    MeasuredFamilySampler.draw_eq,ran]

theorem runLinearWithStoredEntries_complete {source bound tape : Bits} {n trials : Nat}
    {A : Adjacency n} {w : Weights n} {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredChargedCompactCheck.run A w rows bound).1 = some family)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (enough : trials*FairBitWords.width family.length ≤ tape.length) :
    ∃ result fee used,
      (runLinearWithStoredEntries source bound trials tape).1.bind decode =
        some ⟨n,some ((result,fee),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width family.length := by
  simpa only [runLinearWithStoredEntries_value,runLinear_value,
    MeasuredCompactLinearWire.run_matches parsed support,runWithStoredEntries_value,run_value] using
    runWithStoredEntries_complete prepared checked enough

end DirectedFlowCutGap.MeasuredChargedCompactWire
