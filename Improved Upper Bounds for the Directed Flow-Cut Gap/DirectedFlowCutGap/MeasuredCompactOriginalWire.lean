import DirectedFlowCutGap.MeasuredCompactRowSampler
import DirectedFlowCutGap.SerializedGroupedOriginalFactor

/-! Carry the measured compact construction from literal graph and allowance
bits through the bounded draw and output frame. -/
namespace DirectedFlowCutGap.MeasuredCompactOriginalWire

open scoped NNReal ENNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource familyWithGraphOnSource_some
  familyWithGraphOnSource_none familyWithGraphOnSource_paid drawEdges)
open MeasuredGroupedSerializedWire (decode)

def run (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨_,A,w,rows⟩ =>
    let finished := MeasuredCompactRowSampler.run A w rows bound trials tape
    (finished.1,ready.2+finished.2+4)

theorem run_decoded (source bound : Bits) (trials : Nat) (tape : Bits) :
    (run source bound trials tape).1.bind decode =
      (familyWithGraphOnSource source).1.bind fun ⟨n,A,w,rows⟩ =>
        (MeasuredCompactRowSampler.draw A w rows bound trials tape).1.map fun result => ⟨n,drawEdges result⟩ := by
  unfold run
  dsimp only
  cases (familyWithGraphOnSource source).1 with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w,rows⟩ := parsed
    exact MeasuredCompactRowSampler.run_value A w rows bound trials tape

private def slots (length : Nat) : Nat := 2*(length*length+1)

def budget (length boundWidth trials tapeLength : Nat) : Nat :=
  let width := slots length+length+boundWidth+1
  MeasuredOrientedFamilyWire.familyBudget length+8+
    MeasuredCompactRowSampler.budget length (slots length) width trials tapeLength+4

theorem run_paid (source bound : Bits) (trials : Nat) (tape : Bits) :
    (run source bound trials tape).2 ≤ budget source.length bound.length trials tape.length := by
  have prep := familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [run,familyWithGraphOnSource_none parsed]
    unfold budget
    dsimp only
    omega
  | some entry =>
    obtain ⟨n,A,w⟩ := entry
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    obtain ⟨dim,stored⟩ := MeasuredRescaleWire.unpack_fields parsed
    have lengthEq : rows.length = (TwoSidedGroupedDistanceCover.family A w).length := by
      simpa only [List.length_map] using congrArg List.length same
    have sources : DistancePotentialCover.sourceCount A w ≤ n := by
      unfold DistancePotentialCover.sourceCount
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    have groups := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans
      ((min_le_left _ _).trans sources)
    have shape := (TwoSidedGroupedDistanceCover.family_spec A w).2.1
    have fits : rows.length ≤ slots source.length := by
      rw [lengthEq]
      apply shape.trans
      unfold slots
      gcongr
      exact groups.trans dim
    let width := slots source.length+source.length+bound.length+1
    have rowWidth : rows.length ≤ width := fits.trans (by unfold width; omega)
    have storedWidth : source.length ≤ width := by unfold width; omega
    have boundWidth : bound.length ≤ width := by unfold width; omega
    have dimWidth : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans (dim.trans storedWidth)
    have fields (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width :=
      ⟨(stored s t).1.trans storedWidth,(stored s t).2.trans storedWidth⟩
    have phase := (MeasuredCompactRowSampler.run_paid A w rows bound trials tape same dimWidth
      rowWidth boundWidth fields).trans (MeasuredCompactRowSampler.budget_mono dim fits (Nat.le_refl width) trials tape.length)
    simpa [run,ready,budget,width] using Nat.add_le_add_right (Nat.add_le_add prep phase) 4

theorem run_ready {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows family : List (GroupedCutRows n)}
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredCheckedCompaction.run A w rows bound).1 = some family)
    (trials : Nat) (tape : Bits) :
    (run source bound trials tape).1.bind decode =
      some ⟨n,(MeasuredFamilySampler.draw (family.map GroupedCutRows.edges) trials tape).1⟩ := by
  rw [run_decoded,prepared]
  have ready := MeasuredCompactRowSampler.run_ready A w rows bound trials tape checked
  rw [MeasuredCompactRowSampler.run_value] at ready
  simpa [MeasuredCompactRowSampler.draw,checked] using ready

theorem run_valid {source bound tape rest : Bits} {n trials used fee : Nat} {A : Adjacency n}
    {w : Weights n} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : (run source bound trials tape).1.bind decode = some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨rows,ready,sourceRows⟩ := familyWithGraphOnSource_some parsed
  cases checked : (MeasuredCheckedCompaction.run A w rows bound).1 with
  | none => simp [run_decoded,ready,MeasuredCompactRowSampler.draw,checked] at returned
  | some family =>
    rw [run_ready ready checked trials tape] at returned
    have picked : (MeasuredFamilySampler.draw (family.map GroupedCutRows.edges) trials tape).1 =
        some ((some cut,fee),(rest,used)) := by
      simpa only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] using Option.some.inj returned
    rw [MeasuredFamilySampler.draw_eq] at picked
    have supported := EncodedSolverBits.run_support
      (BinaryFamilySampler.choose_binary (family.map GroupedCutRows.edges) trials) picked
    have inFamily := (BinaryFamilySampler.choose_supported (family.map GroupedCutRows.edges) trials supported).1
      cut (by simp)
    exact (MeasuredCheckedCompaction.run_spec A w rows bound sourceRows checked).2.2.1 cut inFamily

theorem run_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {rows family : List (GroupedCutRows n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (prepared : (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩)
    (checked : (MeasuredCheckedCompaction.run A w rows bound).1 = some family)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let cuts := family.map GroupedCutRows.edges
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n ((run source bound trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  intro cuts q law
  obtain ⟨other,otherReady,sourceRows⟩ := familyWithGraphOnSource_some parsed
  have rowEq : other = rows := by
    have equality := Option.some.inj (otherReady.symm.trans prepared)
    simpa only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] using equality
  subst other
  obtain ⟨nonempty,_,_,marginal⟩ := MeasuredCheckedCompaction.run_spec A w rows bound sourceRows checked
  have positive : 0 < cuts.length := by simpa [cuts] using nonempty
  have observed (tape : Bits) :
      SerializedGroupedOriginalFactor.selectedFor n ((run source bound trials tape).1.bind decode) =
        (((MeasuredFamilySampler.draw cuts trials tape).1.map (fun r => r.1.1)).join) := by
    rw [run_ready prepared checked]
    simp [SerializedGroupedOriginalFactor.selectedFor,cuts]
  have actual : law = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have transfer := congrArg
      (PMF.map (fun out : Option (Option (Finset (Fin n × Fin n)) × Nat) => (out.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simpa only [law,q,observed,MeasuredFamilySampler.draw_eq,PMF.map_comp,Function.comp_def,
      Option.map_map,Option.map_some,Option.join_some] using transfer
  rw [actual]
  refine ⟨BinaryFamilySampler.choose_failure cuts positive trials,?_⟩
  intro e edge
  rw [BinaryFamilySampler.choose_marginal cuts positive trials (fun X => e ∈ X)]
  have massNonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/cuts.length := by positivity
  have denom : (0 : ℝ) < cuts.length := by exact_mod_cast positive
  have perArc : (cuts.countP (fun X => decide (e ∈ X)) : ℝ) ≤
      cuts.length*(value bound : ℝ)*(weights w e : ℝ) := by
    exact_mod_cast (show (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      cuts.length*(value bound : ℝ≥0)*weights w e by simpa [cuts] using marginal e edge)
  have ratio := (div_le_iff₀ denom).mpr (perArc.trans_eq
    (show (cuts.length : ℝ)*(value bound : ℝ)*(weights w e : ℝ) =
      ((value bound : ℝ)*weights w e)*cuts.length by ring))
  have scaled : (value bound : ℝ) ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) :=
    by exact_mod_cast fits
  exact (mul_le_of_le_one_left massNonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ratio.trans (mul_le_mul_of_nonneg_right scaled (NNReal.coe_nonneg _)))

end DirectedFlowCutGap.MeasuredCompactOriginalWire
