import DirectedFlowCutGap.MachineRowMajorMaskRead
import DirectedFlowCutGap.MeasuredLiteralCutMask
import DirectedFlowCutGap.MeasuredFallbackCutMasks

/-! Form the included masks by writing a single checked row-major slot. -/
namespace DirectedFlowCutGap.MachineCheckedMaskEnumeration

open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask empty toCut)
open EncodedRoundingInput (arrayBound)
open MachineRowMajorMaskRead (write write_member locate locate_paid writeAt patchBudget)

private theorem insert_value {n : ℕ} (mask : Mask n) (edge : Edge n) :
    writeAt mask (locate edge).1 true = (StoredCorridorCutMask.addEdge mask edge).1 := by
  change (write mask edge true).1 = _
  apply MeasuredLiteralCutMask.cut_injective
  rw [StoredCorridorCutMask.addEdge_cut]
  ext query
  rw [write_member]
  by_cases same : edge = query
  · simp [same]
  · simp [same,Ne.symm same]

def enumerate {n : ℕ} : List (Edge n) → List (Mask n) × ℕ
  | [] => ([empty n],arrayBound (n*n)+1)
  | edge::rest =>
    let omitted := enumerate rest
    let position := locate edge
    let included := omitted.1.map (fun mask => writeAt mask position.1 true)
    (omitted.1++included,omitted.2+position.2+omitted.1.length*(patchBudget n+2))

theorem enumerate_value {n : ℕ} (edges : List (Edge n)) :
    (enumerate edges).1 = (MeasuredFallbackCutMasks.enumerate edges).1 := by
  induction edges with
  | nil => rfl
  | cons edge tail ih =>
    simp only [enumerate,MeasuredFallbackCutMasks.enumerate,ih,List.map_map,Function.comp_def,insert_value]

theorem enumerate_length {n : ℕ} (edges : List (Edge n)) : (enumerate edges).1.length = 2^edges.length :=
  (congrArg List.length (enumerate_value edges)).trans (MeasuredFallbackCutMasks.enumerate_length edges)

private def stepBudget (n : ℕ) : ℕ :=
  arrayBound (n*n)+MachineRowMajorMaskRead.budget n.size+patchBudget n+2

def budget (n count : ℕ) : ℕ := 2^count*stepBudget n

theorem enumerate_paid {n : ℕ} (edges : List (Edge n)) :
    (enumerate edges).2 ≤ budget n edges.length := by
  induction edges with
  | nil => unfold enumerate budget stepBudget; simp; omega
  | cons edge tail ih =>
    let omitted := enumerate tail
    have count : omitted.1.length = 2^tail.length := enumerate_length tail
    have paid := locate_paid edge (Nat.le_refl n.size)
    have first : omitted.2 ≤ 2^tail.length*stepBudget n := ih
    have included : (locate edge).2+omitted.1.length*(patchBudget n+2) ≤ 2^tail.length*stepBudget n := by
      rw [count]
      calc
        _ ≤ 2^tail.length*MachineRowMajorMaskRead.budget n.size+2^tail.length*(patchBudget n+2) :=
          Nat.add_le_add_right (paid.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) _
        _ = 2^tail.length*(MachineRowMajorMaskRead.budget n.size+patchBudget n+2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold stepBudget; omega)
    change omitted.2+(locate edge).2+omitted.1.length*(patchBudget n+2) ≤ 2^(tail.length+1)*stepBudget n
    rw [Nat.add_assoc]
    exact (Nat.add_le_add first included).trans_eq (by rw [Nat.pow_succ]; ring)

end DirectedFlowCutGap.MachineCheckedMaskEnumeration
