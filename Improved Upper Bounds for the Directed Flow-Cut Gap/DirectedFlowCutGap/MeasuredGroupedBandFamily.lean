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

private def minimaCharged {n k : Nat} (coordinates : Fin n → Fin n → Nat × Nat) (period : Nat)
    (groups : Vector (List (Fin n) × Nat) k) : Vector (Vector (Nat × Nat) n) k :=
  Vector.ofFn fun j => Vector.ofFn fun v =>
    MeasuredClippedMin.runCharged period (fun s => coordinates s v) (groups.get j).1

private theorem minimaCharged_clipped {n k : Nat} (coordinates : Fin n → Fin n → Nat × Nat) (period : Nat)
    (groups : Vector (List (Fin n) × Nat) k) (j : Fin k) (v : Fin n) :
    (((minimaCharged coordinates period groups).get j).get v).1 ≤ period := by
  simpa only [minimaCharged,Vector.get_ofFn] using
    MeasuredClippedMin.withinCharged period (fun s => coordinates s v) (groups.get j).1

/-- Form the same clipped bands while charging each reached table read. -/
def familyRowsFromGroupsCharged {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (grouped : ThresholdGroups n) (coordinates : Fin n → Fin n → Nat × Nat) : List (GroupedCutRows n) × Nat :=
  let keys := grouped.2
  let groups := memberRows grouped.1 keys
  let vertices := minimaCharged coordinates periodValue groups
  let cuts := MeasuredClippedBandCut.familyRows A (fun j v => ((vertices.get j).get v).1)
    period periodValue periodEq positive (fun j v =>
      (minimaCharged_clipped coordinates periodValue groups j v).trans periodEq.le)
  (cuts.1,(∑ j : Fin keys.length, (groups.get j).2)+
    (∑ j : Fin keys.length, ∑ v : Fin n, ((vertices.get j).get v).2)+keys.length*(n+2)+cuts.2+4)

theorem familyRowsFromGroupsCharged_refines {n fee : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (grouped : ThresholdGroups n) (coordinates : Fin n → Fin n → Nat × Nat)
    (paid : ∀ s v, (coordinates s v).2 ≤ fee) :
    let charged := familyRowsFromGroupsCharged A period periodValue periodEq positive grouped coordinates
    let prior := familyRowsFromGroups A period periodValue periodEq positive grouped (fun s t => (coordinates s t).1)
    charged.1 = prior.1 ∧ charged.2 ≤ prior.2+grouped.2.length*(n*(n*fee)) := by
  let groups := memberRows grouped.1 grouped.2
  let left := minimaCharged coordinates periodValue groups
  let right := minima (fun s t => (coordinates s t).1) periodValue groups
  have scan (j : Fin grouped.2.length) (v : Fin n) :=
    MeasuredClippedMin.runCharged_refines periodValue (fun s => coordinates s v) (groups.get j).1 (fun s _ => paid s v)
  have same : (fun j v => ((left.get j).get v).1) = fun j v => ((right.get j).get v).1 := by
    funext j v
    simpa only [left,right,minimaCharged,minima,Vector.get_ofFn] using (scan j v).1
  have bound (j : Fin grouped.2.length) (v : Fin n) :
      ((left.get j).get v).2 ≤ ((right.get j).get v).2+n*fee := by
    have count : (groups.get j).1.length ≤ n := by
      simp only [groups,memberRows,Vector.get_ofFn]
      exact MeasuredThresholdSignatures.members_count _ _
    have cost := (scan j v).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right fee count) _)
    simpa only [left,right,minimaCharged,minima,Vector.get_ofFn] using cost
  have total : (∑ j : Fin grouped.2.length, ∑ v : Fin n, ((left.get j).get v).2) ≤
      (∑ j : Fin grouped.2.length, ∑ v : Fin n, ((right.get j).get v).2)+grouped.2.length*(n*(n*fee)) := by
    calc
      _ ≤ ∑ j : Fin grouped.2.length, ∑ v : Fin n, (((right.get j).get v).2+n*fee) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum fun v _ => bound j v)
      _ = _ := by simp [Finset.sum_add_distrib]
  let leftCuts := MeasuredClippedBandCut.familyRows A (fun j v => ((left.get j).get v).1) period periodValue periodEq positive
    (fun j v => (minimaCharged_clipped coordinates periodValue groups j v).trans periodEq.le)
  let rightCuts := MeasuredClippedBandCut.familyRows A (fun j v => ((right.get j).get v).1) period periodValue periodEq positive
    (fun j v => (minima_clipped (fun s t => (coordinates s t).1) periodValue groups j v).trans periodEq.le)
  have sameCuts : leftCuts = rightCuts := by
    unfold leftCuts rightCuts
    congr 1
  change leftCuts.1 = rightCuts.1 ∧
    (∑ j : Fin grouped.2.length, (groups.get j).2)+(∑ j : Fin grouped.2.length, ∑ v : Fin n, ((left.get j).get v).2)+
        grouped.2.length*(n+2)+leftCuts.2+4 ≤
      (∑ j : Fin grouped.2.length, (groups.get j).2)+(∑ j : Fin grouped.2.length, ∑ v : Fin n, ((right.get j).get v).2)+
        grouped.2.length*(n+2)+rightCuts.2+4+grouped.2.length*(n*(n*fee))
  rw [sameCuts]
  exact ⟨rfl,by omega⟩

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

/-- Prepare the grouped clipped coordinates without materializing any cuts. -/
def prepareCoordinates {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coordinates : Fin n → Fin n → Nat) :
    Vector (Vector (Nat × Nat) n) (prepare flag).1.2.length × Nat :=
  let grouped := prepare flag
  let keys := grouped.1.2
  let groups := memberRows grouped.1.1 keys
  let positions := minima coordinates period groups
  (positions,grouped.2+(∑ j : Fin keys.length, (groups.get j).2)+
    (∑ j : Fin keys.length, ∑ v : Fin n, ((positions.get j).get v).2)+keys.length*(n+2)+2)

theorem prepareCoordinates_clipped {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coordinates : Fin n → Fin n → Nat) (j : Fin (prepare flag).1.2.length) (v : Fin n) :
    ((((prepareCoordinates period flag coordinates).1.get j).get v).1) ≤ period :=
  minima_clipped coordinates period _ j v

theorem prepareCoordinates_value {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coordinates : Fin n → Fin n → Nat) (j : Fin (prepare flag).1.2.length) (v : Fin n) :
    ((((prepareCoordinates period flag coordinates).1.get j).get v).1) =
      ((List.finRange n).filter fun s =>
        (List.finRange n).filter (flag s) == (prepare flag).1.2.get j).foldr
        (fun s tail => min (coordinates s v) tail) period := by
  simp only [prepareCoordinates,minima,Vector.get_ofFn,MeasuredClippedMin.run_value,memberRows_value]

def coordinateBudget (n groups width : Nat) : Nat :=
  MeasuredThresholdSignatures.prepareBudget n+groups*MeasuredThresholdSignatures.membersBudget n n+
    groups*n*MeasuredClippedMin.budget width n+groups*(n+2)+2

theorem coordinateBudget_mono {n m k l width limit : Nat} (vertices : n ≤ m)
    (groups : k ≤ l) (fits : width ≤ limit) :
    coordinateBudget n k width ≤ coordinateBudget m l limit := by
  have prepareWork := MeasuredThresholdSignatures.prepareBudget_mono vertices
  have memberWork := MeasuredThresholdSignatures.membersBudget_mono vertices vertices
  have minWork := MeasuredClippedMin.budget_mono fits vertices
  unfold coordinateBudget
  gcongr

private theorem coordinateParts_paid {n width : Nat} (periodValue : Nat)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat)
    (periodSize : periodValue.size ≤ width) (coordinateFit : ∀ s v, (coordinates s v).size ≤ width) :
    let grouped := prepare flag
    let keys := grouped.1.2
    let groups := memberRows grouped.1.1 keys
    let positions := minima coordinates periodValue groups
    (∑ j : Fin keys.length, (groups.get j).2) ≤ keys.length*MeasuredThresholdSignatures.membersBudget n n ∧
    (∑ j : Fin keys.length, ∑ v : Fin n, ((positions.get j).get v).2) ≤
      keys.length*n*MeasuredClippedMin.budget width n := by
  let grouped := prepare flag
  let keys := grouped.1.2
  let groups := memberRows grouped.1.1 keys
  let positions := minima coordinates (periodValue) groups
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
  exact ⟨join,cost⟩

theorem prepareCoordinates_paid {n width : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coordinates : Fin n → Fin n → Nat) (periodSize : period.size ≤ width)
    (coordinateFit : ∀ s v, (coordinates s v).size ≤ width) :
    (prepareCoordinates period flag coordinates).2 ≤ coordinateBudget n (prepare flag).1.2.length width := by
  obtain ⟨join,cost⟩ := coordinateParts_paid period flag coordinates periodSize coordinateFit
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (MeasuredThresholdSignatures.prepare_paid flag) join) cost) _) 2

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
  obtain ⟨join,cost⟩ := coordinateParts_paid (value period) flag coordinates periodSize coordinateFit
  have cuts := MeasuredClippedBandCut.family_paid A (fun j v => ((positions.get j).get v).1)
    period (value period) rfl positive periodFit (minima_clipped coordinates (value period) groups)
  simpa only [family,familyRows,familyRowsFromGroups,MeasuredClippedBandCut.family,budget,
    Nat.add_assoc,grouped,keys,groups,positions] using
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (MeasuredThresholdSignatures.prepare_paid flag) join) cost) (keys.length*(n+2))) cuts) 4

end DirectedFlowCutGap.MeasuredGroupedBandFamily
