import DirectedFlowCutGap.MonotoneInventoryPruning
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

private theorem monotone {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X Y : Finset (Edge n))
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

end DirectedFlowCutGap.MachinePrunedMaskFeasibility
