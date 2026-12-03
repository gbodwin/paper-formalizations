import DirectedFlowCutGap.MeasuredGroupedAllowance
import DirectedFlowCutGap.MeasuredOrientedFamilyWire

/-! Check the actual allowance on a literal graph-only frame. The fees
include both original graph parses and the retained cut preparation. -/
namespace DirectedFlowCutGap.MeasuredGroupedAllowanceWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value)
open MeasuredOrientedFamilyWire (familyRowsOnSource familyOnSource_value)
open MeasuredGroupedAllowance (run run_actual)

def check (source allowance : Bits) : Option Bool × Nat :=
  let sourceGraph := unpackPaid source
  match sourceGraph.1 with
  | none => (none,sourceGraph.2+4)
  | some ⟨n,A,w⟩ =>
    let family := familyRowsOnSource source
    match family.1 with
    | none => (none,sourceGraph.2+family.2+4)
    | some ⟨m,rows⟩ =>
      if same : m = n then
        let cuts : List (GroupedCutRows n) := same ▸ rows
        if positive : 0 < cuts.length then
          let accepted := run A w cuts positive allowance
          (some accepted.1,sourceGraph.2+family.2+accepted.2+8)
        else (none,sourceGraph.2+family.2+8)
      else (none,sourceGraph.2+family.2+8)

private theorem prepared_matches {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) :
    ∃ rows : List (GroupedCutRows n), (familyRowsOnSource source).1 = some ⟨n,rows⟩ ∧
      rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w := by
  have projected := familyOnSource_value source
  rw [parsed] at projected
  change (familyRowsOnSource source).1.map (fun ⟨m,rows⟩ =>
      (⟨m,rows.map GroupedCutRows.edges⟩ : Σ k, DistancePotentialCover.Grouped.FamilyOutput k)) =
    some ⟨n,TwoSidedGroupedDistanceCover.family A w⟩ at projected
  obtain ⟨⟨m,rows⟩,ready,projection⟩ := Option.map_eq_some_iff.mp projected
  have same : m = n := congrArg Sigma.fst projection
  subst m
  exact ⟨rows,ready,by simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using projection⟩

theorem check_value (source allowance : Bits) :
    (check source allowance).1 = (unpack source).map fun ⟨_,A,w⟩ =>
      decide (ActualGroupedMarginal.allowance A w ≤ value allowance) := by
  simp only [check,unpackPaid_value]
  cases parsed : unpack source with
  | none => rfl
  | some graph =>
    obtain ⟨n,A,w⟩ := graph
    obtain ⟨rows,ready,same⟩ := prepared_matches parsed
    have len : rows.length = (TwoSidedGroupedDistanceCover.family A w).length := by
      simpa only [List.length_map] using congrArg List.length same
    have positive : 0 < rows.length := len ▸ (TwoSidedGroupedDistanceCover.family_spec A w).1
    have result : (run A w rows positive allowance).1 =
        decide (ActualGroupedMarginal.allowance A w ≤ value allowance) :=
      Bool.eq_iff_iff.mpr ((run_actual A w rows positive allowance same).trans
        ⟨decide_eq_true,of_decide_eq_true⟩)
    simp [ready,positive,result]


theorem allowance_of_accept {source allowance : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) (accepted : (check source allowance).1 = some true) :
    ActualGroupedMarginal.allowance A w ≤ value allowance := by
  rw [check_value,parsed] at accepted
  exact of_decide_eq_true (Option.some.inj accepted)


private theorem family_length {n : Nat} (A : Adjacency n) (w : Weights n) :
    (TwoSidedGroupedDistanceCover.family A w).length ≤ 2*(n*n+1) := by
  have sources : DistancePotentialCover.sourceCount A w ≤ n := by
    unfold DistancePotentialCover.sourceCount
    exact List.length_filter_le _ _ |>.trans_eq List.length_finRange
  have groups := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans
    ((min_le_left _ _).trans sources)
  exact (TwoSidedGroupedDistanceCover.family_spec A w).2.1.trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right n groups) 1))

private def width (source allowance : Nat) : Nat := 2*(source*source+1)+source+allowance+1

def budget (source allowance : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget source source+MeasuredOrientedFamilyWire.familyBudget source+
    MeasuredGroupedAllowance.budget source (2*(source*source+1)) (width source allowance)+8

theorem check_paid (source allowance : Bits) : (check source allowance).2 ≤ budget source.length allowance.length := by
  let available := width source.length allowance.length
  have fields := MeasuredRescaleWire.unpackPaid_paid source
  have familyFee := (MeasuredOrientedFamilyWire.familyOnSource_paid source :
    (familyRowsOnSource source).2 ≤ MeasuredOrientedFamilyWire.familyBudget source.length)
  simp only [unpackPaid_value] at fields
  simp only [check,unpackPaid_value]
  cases parsed : unpack source with
  | none =>
    simp only [parsed,Option.map_none,Option.getD_none] at fields
    have parser : MeasuredRescaleWire.unpackBudget 0 source.length ≤
        MeasuredRescaleWire.unpackBudget source.length source.length := by
      change ChargedSourceAssembly.parseBudget source.length+(20*0*0+12*0+8)+5 ≤
        ChargedSourceAssembly.parseBudget source.length+(20*source.length*source.length+12*source.length+8)+5
      omega
    unfold budget
    have paid := fields.trans parser
    dsimp only
    omega
  | some input =>
    obtain ⟨n,A,w⟩ := input
    obtain ⟨cuts,ready,same⟩ := prepared_matches parsed
    have len : cuts.length = (TwoSidedGroupedDistanceCover.family A w).length := by
      simpa only [List.length_map] using congrArg List.length same
    have positive : 0 < cuts.length := len ▸ (TwoSidedGroupedDistanceCover.family_spec A w).1
    obtain ⟨vertices,rawFields⟩ := MeasuredRescaleWire.unpack_fields parsed
    have maxCuts : (TwoSidedGroupedDistanceCover.family A w).length ≤
        2*(source.length*source.length+1) := (family_length A w).trans (by gcongr)
    rw [← len] at maxCuts
    have nWidth : n.size ≤ available := (BinaryNaturalOperations.size_le_self n).trans
      (vertices.trans (by unfold available width; omega))
    have cutWidth : cuts.length ≤ available := maxCuts.trans (by unfold available width; omega)
    have wordWidth : allowance.length ≤ available := by unfold available width; omega
    have positiveWidth : 1 ≤ available := by unfold available width; omega
    have weightsWidth (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] available :=
      ⟨(rawFields s t).1.trans (by unfold available width; omega),
        (rawFields s t).2.trans (by unfold available width; omega)⟩
    have fees := (MeasuredGroupedAllowance.run_paid A w cuts positive allowance nWidth wordWidth
      positiveWidth cutWidth weightsWidth).trans (MeasuredGroupedAllowance.budget_mono vertices maxCuts)
    have parser : MeasuredRescaleWire.unpackBudget n source.length ≤
        MeasuredRescaleWire.unpackBudget source.length source.length := by
      change ChargedSourceAssembly.parseBudget source.length+(20*n*n+12*n+8)+5 ≤ _
      change _ ≤ ChargedSourceAssembly.parseBudget source.length+(20*source.length*source.length+12*source.length+8)+5
      gcongr
    simp only [parsed,Option.map_some,Option.getD_some] at fields
    have paid := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (fields.trans parser) familyFee) fees) 8
    simpa [ready,positive,budget,available,MeasuredOrientedFamilyWire.familyOnSource] using paid

end DirectedFlowCutGap.MeasuredGroupedAllowanceWire
