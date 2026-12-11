import DirectedFlowCutGap.MonotoneInventoryPruning
import DirectedFlowCutGap.MinimalInventoryPruning
import DirectedFlowCutGap.MachineCheckedCorridorMask

/-! Skip infeasible mask subtrees. Both branches share one checked edge
position, and inclusion retains the known feasible completion. -/
namespace DirectedFlowCutGap.MachinePrunedMaskFeasibility

open BinaryFractionalWalkOracle (Adjacency)
open EncodedRoundingInput (arrayBound)
open RationalExactEdgeOracle (Edge corridorFeasible)
open StoredCorridorCutMask (Mask empty toCut)
open MachineRowMajorMaskRead (locate locate_value locate_paid write writeAt write_member write_paid patchBudget writeBudget)
open MachineCheckedCorridorMask (check check_value checkBudget check_paid)

private theorem included_cut {n : ℕ} (mask : Mask n) (edge : Edge n) :
    toCut (writeAt mask (locate edge).1 true) = insert edge (toCut mask) := by
  ext other
  change other ∈ toCut (write mask edge true).1 ↔ _
  rw [write_member]
  by_cases same : edge=other
  · simp [same]
  · simp [same,Ne.symm same]

private theorem excluded_cut {n : ℕ} (mask : Mask n) (edge : Edge n) :
    toCut (writeAt mask (locate edge).1 false) = (toCut mask).erase edge :=
  MachineCheckedCorridorMask.erase_value mask edge

private def full {n : ℕ} : List (Edge n) → Mask n × ℕ
  | [] => (empty n,arrayBound (n*n)+1)
  | edge::tail =>
    let reached := full tail
    let extended := write reached.1 edge true
    (extended.1,reached.2+extended.2+1)

private theorem full_cut {n : ℕ} (edges : List (Edge n)) : toCut (full edges).1 = edges.toFinset := by
  induction edges with
  | nil => exact StoredCorridorCutMask.empty_cut _
  | cons edge tail ih =>
    change toCut (writeAt (full tail).1 (locate edge).1 true) = _
    rw [included_cut,ih,List.toFinset_cons]

private def visit {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (selected completion : Mask n) :
    List (Edge n) → Bool → List (Mask n) × ℕ
  | _,false => ([],1)
  | [],true => ([selected],1)
  | edge::tail,true =>
    let indexed := locate edge
    let excludedCompletion := writeAt completion indexed.1 false
    let excludedAccepts := check A D excludedCompletion
    let without := visit A D selected excludedCompletion tail excludedAccepts.1
    let included := writeAt selected indexed.1 true
    let withEdge := visit A D included completion tail true
    (without.1++withEdge.1,without.2+withEdge.2+indexed.2+2*patchBudget n+excludedAccepts.2+3*without.1.length+4)

def build {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (edges : List (Edge n))
    (_distinct : edges.Nodup) : List (Mask n) × ℕ :=
  let initialized := full edges
  let accepts := check A D initialized.1
  let selected := visit A D (empty n) initialized.1 edges accepts.1
  (selected.1,arrayBound (n*n)+initialized.2+accepts.2+selected.2+2)

theorem monotone {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X Y : Finset (Edge n))
    (subset : X ⊆ Y) (accepted : corridorFeasible A D X = true) : corridorFeasible A D Y = true := by
  rw [RationalExactEdgeOracle.corridorFeasible_iff] at accepted ⊢
  intro s t demand path
  obtain ⟨e,occurs,cut⟩ := accepted s t demand path
  exact ⟨e,occurs,subset cut⟩

private theorem visit_value {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (selected completion : Mask n) (edges : List (Edge n)) (flag : Bool)
    (distinct : edges.Nodup) (separate : Disjoint (toCut selected) edges.toFinset)
    (fullSet : toCut completion = toCut selected ∪ edges.toFinset) :
    ((visit A D selected completion edges flag).1.map toCut) =
      (MonotoneInventoryPruning.visit (corridorFeasible A D) (toCut selected) edges flag).1 := by
  induction edges generalizing selected completion flag with
  | nil => cases flag <;> rfl
  | cons edge tail ih =>
    cases flag
    · rfl
    · let absent := writeAt completion (locate edge).1 false
      let present := writeAt selected (locate edge).1 true
      obtain ⟨later,tailDistinct⟩ := List.nodup_cons.mp distinct
      have noHead : edge ∉ toCut selected := by
        intro member
        exact Finset.disjoint_left.mp separate member (List.mem_toFinset.mpr List.mem_cons_self)
      have tailSeparate : Disjoint (toCut selected) tail.toFinset := by
        apply Finset.disjoint_left.mpr
        intro e member inTail
        exact Finset.disjoint_left.mp separate member
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp inTail)))
      have absentSet : toCut absent = toCut selected ∪ tail.toFinset := by
        rw [show toCut absent = (toCut completion).erase edge from excluded_cut completion edge,fullSet]
        ext e
        by_cases same : e=edge
        · subst e
          simp [noHead,later]
        · simp [same,or_comm]
      have presentSet : toCut present = insert edge (toCut selected) := included_cut selected edge
      have presentSeparate : Disjoint (toCut present) tail.toFinset := by
        rw [presentSet,Finset.disjoint_left]
        intro e member inTail
        rcases Finset.mem_insert.mp member with rfl | seen
        · exact later (List.mem_toFinset.mp inTail)
        · exact Finset.disjoint_left.mp tailSeparate seen inTail
      have presentCompletion : toCut completion = toCut present ∪ tail.toFinset := by
        rw [presentSet,MonotoneInventoryPruning.completion_cons]
        exact fullSet
      change ((visit A D selected absent tail (check A D absent).1).1++
          (visit A D present completion tail true).1).map toCut =
        (MonotoneInventoryPruning.visit (corridorFeasible A D) (toCut selected) (edge::tail) true).1
      rw [List.map_append,
        ih selected absent _ tailDistinct tailSeparate absentSet,
        ih present completion true tailDistinct presentSeparate presentCompletion]
      simp only [MonotoneInventoryPruning.visit,check_value,absentSet,presentSet]

theorem build_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (edges : List (Edge n)) (distinct : edges.Nodup) :
    (build A D edges distinct).1.map toCut =
      (edges.reverse.sublists.map List.toFinset).filter (corridorFeasible A D) := by
  have complete : toCut (full edges).1 = toCut (empty n) ∪ edges.toFinset := by
    simp only [full_cut,StoredCorridorCutMask.empty_cut,Finset.empty_union]
  have separate : Disjoint (toCut (empty n)) edges.toFinset := by simp [StoredCorridorCutMask.empty_cut]
  simp only [build]
  rw [visit_value A D _ _ edges _ distinct separate complete,check_value,complete]
  have reached := MonotoneInventoryPruning.run_value (corridorFeasible A D) (monotone A D) (toCut (empty n)) edges
  simpa only [MonotoneInventoryPruning.run,StoredCorridorCutMask.empty_cut,Finset.empty_union] using reached

private def fullBudget (n count : ℕ) : ℕ := arrayBound (n*n)+1+count*(writeBudget n n.size+1)

private theorem full_paid {n : ℕ} (edges : List (Edge n)) : (full edges).2 ≤ fullBudget n edges.length := by
  induction edges with
  | nil => simp [full,fullBudget]
  | cons edge tail ih =>
    have extended := write_paid (full tail).1 edge true (Nat.le_refl n.size)
    simp only [full,List.length_cons,fullBudget,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

private theorem visit_length {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (selected completion : Mask n) (edges : List (Edge n)) (flag : Bool) :
    (visit A D selected completion edges flag).1.length ≤ 2^edges.length := by
  induction edges generalizing selected completion flag with
  | nil => cases flag <;> simp [visit]
  | cons edge tail ih =>
    cases flag
    · simp [visit]
    · let excluded := writeAt completion (locate edge).1 false
      let included := writeAt selected (locate edge).1 true
      have less := ih selected excluded (check A D excluded).1
      have more := ih included completion true
      change ((visit A D selected excluded tail (check A D excluded).1).1++
        (visit A D included completion tail true).1).length ≤ _
      rw [List.length_append,List.length_cons,Nat.pow_succ]
      omega

theorem build_length {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (edges : List (Edge n))
    (distinct : edges.Nodup) : (build A D edges distinct).1.length ≤ 2^edges.length :=
  visit_length A D (empty n) (full edges).1 edges (check A D (full edges).1).1

private def branchBudget (n demandCount : ℕ) : ℕ :=
  MachineRowMajorMaskRead.budget n.size+2*patchBudget n+checkBudget n demandCount+4

private def visitBudget (n demandCount count : ℕ) : ℕ :=
  2^count*(count*(branchBudget n demandCount+3)+1)

private theorem visit_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (selected completion : Mask n) (edges : List (Edge n)) (flag : Bool) :
    (visit A D selected completion edges flag).2 ≤ visitBudget n D.length edges.length := by
  induction edges generalizing selected completion flag with
  | nil => cases flag <;> simp [visit,visitBudget]
  | cons edge tail ih =>
    cases flag
    · have positive := Nat.two_pow_pos (edge::tail).length
      have allowance : 1 ≤ (edge::tail).length*(branchBudget n D.length+3)+1 := by omega
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos positive allowance).ne'
    · let indexed := locate edge
      let excluded := writeAt completion indexed.1 false
      let included := writeAt selected indexed.1 true
      let tested := check A D excluded
      let left := visit A D selected excluded tail tested.1
      let right := visit A D included completion tail true
      let limit := 2^tail.length
      let fees := branchBudget n D.length
      have count : left.1.length ≤ limit := visit_length A D selected excluded tail tested.1
      have fee := locate_paid edge (Nat.le_refl n.size)
      have checked := check_paid A D excluded
      have head : indexed.2+2*patchBudget n+tested.2+4 ≤ fees := by
        change indexed.2 ≤ MachineRowMajorMaskRead.budget n.size at fee
        change tested.2 ≤ checkBudget n D.length at checked
        unfold fees branchBudget
        omega
      have combined : left.2+right.2 ≤ 2*visitBudget n D.length tail.length := by
        have l : left.2 ≤ visitBudget n D.length tail.length := ih selected excluded tested.1
        have r : right.2 ≤ visitBudget n D.length tail.length := ih included completion true
        omega
      have overhead : indexed.2+2*patchBudget n+tested.2+3*left.1.length+4 ≤ 2*limit*(fees+3) := by
        calc
          _ ≤ fees+3*limit := by omega
          _ ≤ limit*fees+3*limit := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos tail.length)) _
          _ = limit*(fees+3) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      change left.2+right.2+indexed.2+2*patchBudget n+tested.2+3*left.1.length+4 ≤ _
      calc
        _ ≤ 2*visitBudget n D.length tail.length+2*limit*(fees+3) := by omega
        _ = visitBudget n D.length (edge::tail).length := by
          simp only [visitBudget,limit,fees,List.length_cons,Nat.pow_succ]
          ring

def budget (n demandCount count : ℕ) : ℕ :=
  arrayBound (n*n)+fullBudget n count+checkBudget n demandCount+visitBudget n demandCount count+2

theorem budget_mono {n demandCount small large : ℕ} (le : small ≤ large) :
    budget n demandCount small ≤ budget n demandCount large := by
  have init : fullBudget n small ≤ fullBudget n large := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have traverse : visitBudget n demandCount small ≤ visitBudget n demandCount large := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  unfold budget
  omega

theorem build_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (edges : List (Edge n)) (distinct : edges.Nodup) :
    (build A D edges distinct).2 ≤ budget n D.length edges.length := by
  let init := full edges
  let accepted := check A D init.1
  have setup : init.2 ≤ fullBudget n edges.length := full_paid edges
  have checked : accepted.2 ≤ checkBudget n D.length := check_paid A D init.1
  have visited := visit_paid A D (empty n) init.1 edges accepted.1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left setup _) checked) visited) 2

private def checkUnlessLast {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n)
    (last known : Bool) : Bool × ℕ :=
  if last then (known,1) else check A D mask

private theorem checkUnlessLast_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n)
    (last known : Bool) (sound : last = true → known = corridorFeasible A D (toCut mask)) :
    (checkUnlessLast A D mask last known).1 = corridorFeasible A D (toCut mask) := by
  simp only [checkUnlessLast]
  split
  · exact sound ‹last = true›
  · exact check_value A D mask

private theorem checkUnlessLast_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n)
    (last known : Bool) : (checkUnlessLast A D mask last known).2 ≤ checkBudget n D.length := by
  simp only [checkUnlessLast]
  split
  · unfold checkBudget
    omega
  · exact check_paid A D mask

private def visitMinimal {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (selected completion : Mask n) : List (Edge n) → Bool → Bool → List (Mask n) × ℕ
  | _,_,false => ([],1)
  | _,true,true =>
    let minimal := finish selected
    (if minimal.1 then [selected] else [],minimal.2+1)
  | [],false,true => ([],1)
  | edge::tail,false,true =>
    let indexed := locate edge
    let excluded := writeAt completion indexed.1 false
    let exclusion := checkUnlessLast A D excluded tail.isEmpty false
    let included := writeAt selected indexed.1 true
    let inclusion := checkUnlessLast A D included tail.isEmpty true
    let without := visitMinimal A D finish selected excluded tail false exclusion.1
    let withEdge := visitMinimal A D finish included completion tail inclusion.1 true
    (without.1++withEdge.1,
      without.2+withEdge.2+indexed.2+2*patchBudget n+exclusion.2+inclusion.2+3*without.1.length+7)

def buildMinimal {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (edges : List (Edge n)) (_distinct : edges.Nodup) : List (Mask n) × ℕ :=
  let initialized := full edges
  let completion := check A D initialized.1
  if completion.1 then
    let selected := empty n
    let accepted := check A D selected
    let found := visitMinimal A D finish selected initialized.1 edges accepted.1 true
    (found.1,arrayBound (n*n)+initialized.2+completion.2+accepted.2+found.2+3)
  else ([],initialized.2+completion.2+2)

private theorem visitMinimal_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (keep : Finset (Edge n) → Bool)
    (finishValue : ∀ mask, corridorFeasible A D (toCut mask) = true → (finish mask).1 = keep (toCut mask))
    (selected completion : Mask n) (edges : List (Edge n)) (distinct : edges.Nodup)
    (separate : Disjoint (toCut selected) edges.toFinset)
    (fullSet : toCut completion = toCut selected ∪ edges.toFinset) :
    (visitMinimal A D finish selected completion edges (corridorFeasible A D (toCut selected))
      (corridorFeasible A D (toCut completion))).1.map toCut =
      MinimalInventoryPruning.visit (corridorFeasible A D) keep (toCut selected) edges
        (corridorFeasible A D (toCut selected)) (corridorFeasible A D (toCut completion)) := by
  induction edges generalizing selected completion with
  | nil =>
    cases completeFlag : corridorFeasible A D (toCut completion)
    · simp [visitMinimal,MinimalInventoryPruning.visit]
    · cases selectedFlag : corridorFeasible A D (toCut selected)
      · simp [visitMinimal,MinimalInventoryPruning.visit]
      · simp only [visitMinimal,MinimalInventoryPruning.visit,finishValue selected selectedFlag]
        split <;> rfl
  | cons edge tail ih =>
    cases completeFlag : corridorFeasible A D (toCut completion)
    · simp [visitMinimal,MinimalInventoryPruning.visit]
    · cases selectedFlag : corridorFeasible A D (toCut selected)
      · let absent := writeAt completion (locate edge).1 false
        let present := writeAt selected (locate edge).1 true
        obtain ⟨later,tailDistinct⟩ := List.nodup_cons.mp distinct
        have noHead : edge ∉ toCut selected := by
          intro member
          exact Finset.disjoint_left.mp separate member (List.mem_toFinset.mpr List.mem_cons_self)
        have tailSeparate : Disjoint (toCut selected) tail.toFinset := by
          apply Finset.disjoint_left.mpr
          intro e member inTail
          exact Finset.disjoint_left.mp separate member
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp inTail)))
        have absentSet : toCut absent = toCut selected ∪ tail.toFinset := by
          rw [show toCut absent = (toCut completion).erase edge from excluded_cut completion edge,fullSet]
          ext e
          by_cases same : e=edge
          · subst e
            simp [noHead,later]
          · simp [same,or_comm]
        have presentSet : toCut present = insert edge (toCut selected) := included_cut selected edge
        have presentSeparate : Disjoint (toCut present) tail.toFinset := by
          rw [presentSet,Finset.disjoint_left]
          intro e member inTail
          rcases Finset.mem_insert.mp member with rfl | seen
          · exact later (List.mem_toFinset.mp inTail)
          · exact Finset.disjoint_left.mp tailSeparate seen inTail
        have presentCompletion : toCut completion = toCut present ∪ tail.toFinset := by
          rw [presentSet,MonotoneInventoryPruning.completion_cons]
          exact fullSet
        have absentCheck : (checkUnlessLast A D absent tail.isEmpty false).1 = corridorFeasible A D (toCut absent) := by
          apply checkUnlessLast_value
          intro last
          have empty : tail = [] := List.isEmpty_iff.mp last
          simp only [absentSet,empty,List.toFinset_nil,Finset.union_empty,selectedFlag]
        have presentCheck : (checkUnlessLast A D present tail.isEmpty true).1 = corridorFeasible A D (toCut present) := by
          apply checkUnlessLast_value
          intro last
          have empty : tail = [] := List.isEmpty_iff.mp last
          simp only [empty,List.toFinset_nil,Finset.union_empty] at presentCompletion
          rw [← presentCompletion,completeFlag]
        have without := ih selected absent tailDistinct tailSeparate absentSet
        have withEdge := ih present completion tailDistinct presentSeparate presentCompletion
        rw [selectedFlag] at without
        rw [completeFlag] at withEdge
        simp only [visitMinimal,MinimalInventoryPruning.visit,List.map_append]
        change ((visitMinimal A D finish selected absent tail false (checkUnlessLast A D absent tail.isEmpty false).1).1.map toCut ++
            (visitMinimal A D finish present completion tail (checkUnlessLast A D present tail.isEmpty true).1 true).1.map toCut) = _
        rw [absentCheck,presentCheck,without,withEdge,absentSet,presentSet]
      · simp only [visitMinimal,MinimalInventoryPruning.visit,finishValue selected selectedFlag]
        split <;> rfl

theorem buildMinimal_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (keep : Finset (Edge n) → Bool)
    (accepted : ∀ X, keep X = true → corridorFeasible A D X = true)
    (reject : ∀ X Y, X ⊆ Y → X ≠ Y → corridorFeasible A D X = true → keep Y = false)
    (finishValue : ∀ mask, corridorFeasible A D (toCut mask) = true → (finish mask).1 = keep (toCut mask))
    (edges : List (Edge n)) (distinct : edges.Nodup) :
    (buildMinimal A D finish edges distinct).1.map toCut = (edges.reverse.sublists.map List.toFinset).filter keep := by
  have fullSet : toCut (full edges).1 = toCut (empty n) ∪ edges.toFinset := by
    simp only [full_cut,StoredCorridorCutMask.empty_cut,Finset.empty_union]
  have separate : Disjoint (toCut (empty n)) edges.toFinset := by simp [StoredCorridorCutMask.empty_cut]
  have visited := visitMinimal_value A D finish keep finishValue (empty n) (full edges).1 edges distinct separate fullSet
  have proof := MinimalInventoryPruning.visit_value (corridorFeasible A D) keep (monotone A D) accepted reject
    (toCut (empty n)) edges distinct separate
  rw [← fullSet] at proof
  have expected : (MinimalInventoryPruning.completions (toCut (empty n)) edges).filter keep =
      (edges.reverse.sublists.map List.toFinset).filter keep := by
    simp only [MinimalInventoryPruning.completions,StoredCorridorCutMask.empty_cut,Finset.empty_union]
  rw [expected] at proof
  simp only [buildMinimal,check_value]
  split
  · rename_i completeFlag
    simp only [completeFlag] at visited proof
    exact visited.trans proof
  · rename_i failed
    rw [Bool.eq_false_of_not_eq_true failed,MinimalInventoryPruning.visit] at proof
    exact proof

private theorem visitMinimal_length {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (selected completion : Mask n) (edges : List (Edge n)) (selectedFlag completeFlag : Bool) :
    (visitMinimal A D finish selected completion edges selectedFlag completeFlag).1.length ≤ 2^edges.length := by
  induction edges generalizing selected completion selectedFlag completeFlag with
  | nil =>
    cases completeFlag <;> cases selectedFlag <;> simp [visitMinimal]
    split <;> simp
  | cons edge tail ih =>
    cases completeFlag
    · simp [visitMinimal]
    · cases selectedFlag
      · let excluded := writeAt completion (locate edge).1 false
        let included := writeAt selected (locate edge).1 true
        let exclusion := checkUnlessLast A D excluded tail.isEmpty false
        let inclusion := checkUnlessLast A D included tail.isEmpty true
        have less := ih selected excluded false exclusion.1
        have more := ih included completion inclusion.1 true
        change ((visitMinimal A D finish selected excluded tail false exclusion.1).1++
          (visitMinimal A D finish included completion tail inclusion.1 true).1).length ≤ _
        rw [List.length_append,List.length_cons,Nat.pow_succ]
        omega
      · simp only [visitMinimal]
        split
        · exact Nat.two_pow_pos _
        · exact Nat.zero_le _

private def visitMinimalBudget (n demandCount count cap : ℕ) : ℕ :=
  2^count*(count*(branchBudget n demandCount+checkBudget n demandCount+3+3)+(cap+1))

private theorem visitMinimalBudget_base {n demandCount count cap : ℕ} :
    cap+1 ≤ visitMinimalBudget n demandCount count cap := by
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

private theorem visitMinimal_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (cap : ℕ) (finishPaid : ∀ mask, (finish mask).2 ≤ cap)
    (selected completion : Mask n) (edges : List (Edge n)) (selectedFlag completeFlag : Bool) :
    (visitMinimal A D finish selected completion edges selectedFlag completeFlag).2 ≤
      visitMinimalBudget n D.length edges.length cap := by
  induction edges generalizing selected completion selectedFlag completeFlag with
  | nil =>
    have base : 1 ≤ cap+1 := by omega
    have endFee : (finish selected).2+1 ≤ cap+1 := Nat.add_le_add_right (finishPaid selected) _
    cases completeFlag <;> cases selectedFlag <;> first
      | exact base.trans visitMinimalBudget_base
      | exact endFee.trans visitMinimalBudget_base
  | cons edge tail ih =>
    cases completeFlag
    · exact (show 1 ≤ cap+1 by omega).trans visitMinimalBudget_base
    · cases selectedFlag
      · let indexed := locate edge
        let excluded := writeAt completion indexed.1 false
        let included := writeAt selected indexed.1 true
        let exclusion := checkUnlessLast A D excluded tail.isEmpty false
        let inclusion := checkUnlessLast A D included tail.isEmpty true
        let left := visitMinimal A D finish selected excluded tail false exclusion.1
        let right := visitMinimal A D finish included completion tail inclusion.1 true
        let limit := 2^tail.length
        let fees := branchBudget n D.length+checkBudget n D.length+3
        have count : left.1.length ≤ limit := visitMinimal_length A D finish selected excluded tail false exclusion.1
        have fee := locate_paid edge (Nat.le_refl n.size)
        have excludedPaid := checkUnlessLast_paid A D excluded tail.isEmpty false
        have includedPaid := checkUnlessLast_paid A D included tail.isEmpty true
        have head : indexed.2+2*patchBudget n+exclusion.2+inclusion.2+7 ≤ fees := by
          change indexed.2 ≤ MachineRowMajorMaskRead.budget n.size at fee
          change exclusion.2 ≤ checkBudget n D.length at excludedPaid
          change inclusion.2 ≤ checkBudget n D.length at includedPaid
          unfold fees branchBudget
          omega
        have combined : left.2+right.2 ≤ 2*visitMinimalBudget n D.length tail.length cap := by
          have l : left.2 ≤ visitMinimalBudget n D.length tail.length cap := ih selected excluded false exclusion.1
          have r : right.2 ≤ visitMinimalBudget n D.length tail.length cap := ih included completion inclusion.1 true
          omega
        have overhead : indexed.2+2*patchBudget n+exclusion.2+inclusion.2+3*left.1.length+7 ≤ 2*limit*(fees+3) := by
          calc
            _ ≤ fees+3*limit := by omega
            _ ≤ limit*fees+3*limit := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos tail.length)) _
            _ = limit*(fees+3) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        change left.2+right.2+indexed.2+2*patchBudget n+exclusion.2+inclusion.2+3*left.1.length+7 ≤ _
        calc
          _ ≤ 2*visitMinimalBudget n D.length tail.length cap+2*limit*(fees+3) := by omega
          _ = visitMinimalBudget n D.length (edge::tail).length cap := by
            simp only [visitMinimalBudget,limit,fees,List.length_cons,Nat.pow_succ]
            ring
      · exact (Nat.add_le_add_right (finishPaid selected) _).trans visitMinimalBudget_base

def minimalBudget (n demandCount count cap : ℕ) : ℕ :=
  arrayBound (n*n)+fullBudget n count+2*checkBudget n demandCount+visitMinimalBudget n demandCount count cap+3

theorem minimalBudget_mono {n demandCount small large cap : ℕ} (le : small ≤ large) :
    minimalBudget n demandCount small cap ≤ minimalBudget n demandCount large cap := by
  have init : fullBudget n small ≤ fullBudget n large := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have traverse : visitMinimalBudget n demandCount small cap ≤ visitMinimalBudget n demandCount large cap := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  unfold minimalBudget
  omega

theorem buildMinimal_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (finish : Mask n → Bool × ℕ)
    (cap : ℕ) (finishPaid : ∀ mask, (finish mask).2 ≤ cap) (edges : List (Edge n)) (distinct : edges.Nodup) :
    (buildMinimal A D finish edges distinct).2 ≤ minimalBudget n D.length edges.length cap := by
  let initialized := full edges
  let completed := check A D initialized.1
  let accepted := check A D (empty n)
  have setup : initialized.2 ≤ fullBudget n edges.length := full_paid edges
  have root : completed.2 ≤ checkBudget n D.length := check_paid A D initialized.1
  have first : accepted.2 ≤ checkBudget n D.length := check_paid A D (empty n)
  have found := visitMinimal_paid A D finish cap finishPaid (empty n) initialized.1 edges accepted.1 true
  simp only [buildMinimal,minimalBudget]
  split
  · change arrayBound (n*n)+initialized.2+completed.2+accepted.2+
      (visitMinimal A D finish (empty n) initialized.1 edges accepted.1 true).2+3 ≤ _
    omega
  · change initialized.2+completed.2+2 ≤ _
    omega

end DirectedFlowCutGap.MachinePrunedMaskFeasibility
