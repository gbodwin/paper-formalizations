import DirectedFlowCutGap.MeasuredDirectDemandMask
import DirectedFlowCutGap.EncodedRoundingInput

namespace DirectedFlowCutGap.StoredCorridorCutMask

open RationalExactEdgeOracle (Edge)
open EncodedRoundingInput (arrayBound tabulate tabulate_bound tabulate_get)
open MeasuredDirectDemandMask (labelEq labelEq_paid labelEq_value comparisonCap)
open EncodedArrayStorage (readCallback)

abbrev Mask (n : ℕ) := Vector Bool (n*n)

variable {n : ℕ}

def read (mask : Mask n) (e : Edge n) : Bool × ℕ :=
  readCallback mask (finProdFinEquiv e)

def toCut (mask : Mask n) : Finset (Edge n) :=
  Finset.univ.filter fun e => (read mask e).1

theorem mem_toCut (mask : Mask n) (e : Edge n) : e ∈ toCut mask ↔ (read mask e).1 = true := by
  simp [toCut]

def empty (n : ℕ) : Mask n := Vector.replicate (n*n) false

theorem empty_cut (n : ℕ) : toCut (empty n) = ∅ := by
  ext e
  simp [mem_toCut, empty, read, readCallback]

private def addEdgeCell (mask : Mask n) (edge : Edge n) (i : Fin (n*n)) : Bool × ℕ :=
  let other := finProdFinEquiv.symm i
  let source := labelEq edge.1 other.1
  let target := labelEq edge.2 other.2
  if source.1 && target.1 then (true, source.2 + target.2 + 2)
  else
    let before := readCallback mask i
    (before.1, source.2 + target.2 + before.2 + 2)

def addEdge (mask : Mask n) (edge : Edge n) : Mask n × ℕ :=
  tabulate (addEdgeCell mask edge)

theorem addEdge_cut (mask : Mask n) (edge : Edge n) :
    toCut (addEdge mask edge).1 = insert edge (toCut mask) := by
  ext other
  simp only [mem_toCut, Finset.mem_insert, addEdge, read, readCallback, tabulate_get,
    addEdgeCell, Equiv.symm_apply_apply, labelEq_value]
  by_cases same : edge = other
  · simp [same]
  · have different : ¬ (edge.1 = other.1 ∧ edge.2 = other.2) := fun both => same (Prod.ext both.1 both.2)
    simp [different, Ne.symm same]

def addEdgeBudget (n : ℕ) : ℕ :=
  n*n*(2*comparisonCap n+9) + arrayBound (n*n)

theorem addEdge_paid (mask : Mask n) (edge : Edge n) :
    (addEdge mask edge).2 ≤ addEdgeBudget n := by
  apply tabulate_bound
  intro i
  have source := labelEq_paid edge.1 (finProdFinEquiv.symm i).1
  have target := labelEq_paid edge.2 (finProdFinEquiv.symm i).2
  simp only [addEdgeCell, readCallback]
  by_cases same : ((labelEq edge.1 (finProdFinEquiv.symm i).1).1 &&
      (labelEq edge.2 (finProdFinEquiv.symm i).2).1) = true
  · simp only [same, ite_true]
    omega
  · simp only [same, Bool.false_eq_true, ite_false]
    omega

private def unionCell (left right : Mask n) (i : Fin (n*n)) : Bool × ℕ :=
  let first := readCallback left i
  let last := readCallback right i
  (first.1 || last.1, first.2 + last.2 + 1)

def union (left right : Mask n) : Mask n × ℕ := tabulate (unionCell left right)

theorem union_cut (left right : Mask n) :
    toCut (union left right).1 = toCut left ∪ toCut right := by
  ext edge
  simp only [Finset.mem_union, mem_toCut, union, read, readCallback, tabulate_get, unionCell, Bool.or_eq_true]

theorem union_paid (left right : Mask n) :
    (union left right).2 ≤ n*n*15 + arrayBound (n*n) :=
  tabulate_bound _ 15 (fun _ => le_rfl)

end DirectedFlowCutGap.StoredCorridorCutMask
