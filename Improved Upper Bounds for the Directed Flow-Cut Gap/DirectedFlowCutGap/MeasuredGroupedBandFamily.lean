import DirectedFlowCutGap.MeasuredThresholdSignatures
import DirectedFlowCutGap.MeasuredClippedMin
import DirectedFlowCutGap.MeasuredClippedBandCut

/-! Group retained threshold flags, take each group's clipped minimum, and
build its exact ordered cut family. Charges use the retained-cell model. -/
namespace DirectedFlowCutGap.MeasuredGroupedBandFamily

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredThresholdSignatures (prepare members)

private def keyed {n : Nat} (keys : List (List (Fin n))) : Vector (List (Fin n)) keys.length :=
  ⟨keys.toArray, by simp⟩

private theorem keyed_get {n : Nat} (keys : List (List (Fin n))) (j : Fin keys.length) :
    (keyed keys).get j = keys.get j := by
  simp [keyed,Vector.get_eq_getElem,List.get_eq_getElem]

private def memberRows {n : Nat} (rows : Vector (List (Fin n)) n) (keys : List (List (Fin n))) :
    Vector (List (Fin n) × Nat) keys.length :=
  let keysArray := keyed keys
  Vector.ofFn fun j => members rows (keysArray.get j)

private def minima {n k : Nat} (coordinates : Fin n → Fin n → Nat) (period : Nat)
    (groups : Vector (List (Fin n) × Nat) k) : Vector (Vector (Nat × Nat) n) k :=
  Vector.ofFn fun j => Vector.ofFn fun v =>
    MeasuredClippedMin.run period (fun s => coordinates s v) (groups.get j).1

private theorem minima_clipped {n k : Nat} (coordinates : Fin n → Fin n → Nat) (period : Nat)
    (groups : Vector (List (Fin n) × Nat) k) (j : Fin k) (v : Fin n) :
    (((minima coordinates period groups).get j).get v).1 ≤ period := by
  simpa only [minima,Vector.get_ofFn] using
    MeasuredClippedMin.within period (fun s => coordinates s v) (groups.get j).1

abbrev ThresholdGroups (n : Nat) := Vector (List (Fin n)) n × List (List (Fin n))

/-- Continue with the threshold groups already prepared by the caller. -/
def familyRowsFromGroups {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (grouped : ThresholdGroups n) (coordinates : Fin n → Fin n → Nat) :
    List (GroupedCutRows n) × Nat :=
  let keys := grouped.2
  let groups := memberRows grouped.1 keys
  let vertices := minima coordinates periodValue groups
  let cuts := MeasuredClippedBandCut.familyRows A (fun j v => ((vertices.get j).get v).1)
    period periodValue periodEq positive (fun j v =>
      (minima_clipped coordinates periodValue groups j v).trans periodEq.le)
  (cuts.1, (∑ j : Fin keys.length, (groups.get j).2)+
    (∑ j : Fin keys.length, ∑ v : Fin n, ((vertices.get j).get v).2)+
    keys.length*(n+2)+cuts.2+4)

def familyRows {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat) :
    List (GroupedCutRows n) × Nat :=
  let grouped := prepare flag
  let continued := familyRowsFromGroups A period periodValue periodEq positive grouped.1 coordinates
  (continued.1,grouped.2+continued.2)

def family {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat) :
    List (Finset (Fin n × Fin n)) × Nat :=
  let rows := familyRows A period periodValue periodEq positive flag coordinates
  (rows.1.map GroupedCutRows.edges,rows.2)

theorem familyRows_project {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat) :
    (familyRows A period periodValue periodEq positive flag coordinates).1.map GroupedCutRows.edges =
      (family A period periodValue periodEq positive flag coordinates).1 := rfl

private theorem memberRows_value {n : Nat} (flag : Fin n → Fin n → Bool)
    (keys : List (List (Fin n))) (j : Fin keys.length) :
    ((memberRows (prepare flag).1.1 keys).get j).1 =
      (List.finRange n).filter (fun s => (List.finRange n).filter (flag s) == keys.get j) := by
  simp only [memberRows,Vector.get_ofFn,keyed_get,MeasuredThresholdSignatures.members_value,
    MeasuredThresholdSignatures.prepare_signatures]

theorem family_value {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat) :
    (family A period periodValue periodEq positive flag coordinates).1 =
      let vertices := List.finRange n
      let signature := fun s => vertices.filter (flag s)
      let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
      let positions := fun (j : Fin keys.length) (v : Fin n) =>
        (vertices.filter fun s => signature s == keys.get j).foldr
          (fun s tail => min (coordinates s v) tail) (value period)
      MultiplePotentialBands.family A positions (value period) := by
  subst periodValue
  simp only [family,familyRows,familyRowsFromGroups,MeasuredClippedBandCut.familyRows_project,MeasuredClippedBandCut.family_value,
    minima,Vector.get_ofFn,
    MeasuredClippedMin.run_value,memberRows_value]
  exact congrArg (fun keys : List (List (Fin n)) => MultiplePotentialBands.family A
    (fun j v => ((List.finRange n).filter (fun s => (List.finRange n).filter (flag s) == keys.get j)).foldr
      (fun s tail => min (coordinates s v) tail) (value period)) (value period))
    (MeasuredThresholdSignatures.prepare_groups flag)

def budget (n groups width : Nat) : Nat :=
  MeasuredThresholdSignatures.prepareBudget n+groups*MeasuredThresholdSignatures.membersBudget n n+
    groups*n*MeasuredClippedMin.budget width n+groups*(n+2)+
    MeasuredClippedBandCut.budget n groups width+4

theorem budget_mono {n m k l width limit : Nat} (vertices : n ≤ m) (groups : k ≤ l)
    (fits : width ≤ limit) : budget n k width ≤ budget m l limit := by
  have prepareWork := MeasuredThresholdSignatures.prepareBudget_mono vertices
  have memberWork := MeasuredThresholdSignatures.membersBudget_mono vertices vertices
  have minimaWork := MeasuredClippedMin.budget_mono fits vertices
  have emitWork := MeasuredClippedBandCut.budget_mono vertices groups fits
  unfold budget
  gcongr

theorem family_paid {n width : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat)
    (periodFit : period.length ≤ width) (coordinateFit : ∀ s v, (coordinates s v).size ≤ width) :
    (family A period periodValue periodEq positive flag coordinates).2 ≤
      budget n (prepare flag).1.2.length width := by
  subst periodValue
  let grouped := prepare flag
  let keys := grouped.1.2
  let groups := memberRows grouped.1.1 keys
  let positions := minima coordinates (value period) groups
  have periodSize := (Nat.size_le.mpr (value_lt period)).trans periodFit
  have join : (∑ j : Fin keys.length, (groups.get j).2) ≤
      keys.length*MeasuredThresholdSignatures.membersBudget n n := by
    calc
      _ ≤ ∑ _j : Fin keys.length, MeasuredThresholdSignatures.membersBudget n n := by
        apply Finset.sum_le_sum
        intro j _
        simp only [groups,memberRows,Vector.get_ofFn,keyed_get]
        exact MeasuredThresholdSignatures.members_paid _ _
          (MeasuredThresholdSignatures.groupWidth_le flag (List.get_mem keys j))
      _ = _ := by simp
  have cost : (∑ j : Fin keys.length, ∑ v : Fin n, ((positions.get j).get v).2) ≤
      keys.length*n*MeasuredClippedMin.budget width n := by
    calc
      _ ≤ ∑ _j : Fin keys.length, ∑ _v : Fin n, MeasuredClippedMin.budget width n := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro v _
        have count : (groups.get j).1.length ≤ n := by
          simp only [groups,memberRows,Vector.get_ofFn]
          exact MeasuredThresholdSignatures.members_count _ _
        simp only [positions,minima,Vector.get_ofFn]
        exact (MeasuredClippedMin.run_paid _ (fun s => coordinates s v) (groups.get j).1
          periodSize (fun s _ => coordinateFit s v)).trans (by unfold MeasuredClippedMin.budget; gcongr)
      _ = _ := by simp [Nat.mul_assoc]
  have cuts := MeasuredClippedBandCut.family_paid A (fun j v => ((positions.get j).get v).1)
    period (value period) rfl positive periodFit (minima_clipped coordinates (value period) groups)
  simpa only [family,familyRows,familyRowsFromGroups,MeasuredClippedBandCut.family,budget,
    Nat.add_assoc,grouped,keys,groups,positions] using
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (MeasuredThresholdSignatures.prepare_paid flag) join) cost) (keys.length*(n+2))) cuts) 4

end DirectedFlowCutGap.MeasuredGroupedBandFamily
