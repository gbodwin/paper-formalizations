import DirectedFlowCutGap.StoredCorridorCutMask
import DirectedFlowCutGap.AddressedVectorSetup

namespace DirectedFlowCutGap.MeasuredCorridorMaskOutput

open BinaryArithmetic (Bits)
open StoredCorridorCutMask (Mask)
open EncodedRoundingInput (arrayBound tabulate tabulate_get tabulate_bound)

private def fields {n : ℕ} (mask : Mask n) : Vector Bits (n*n) × ℕ :=
  tabulate fun i =>
    let observed := EncodedArrayStorage.readCallback mask i
    ([observed.1], observed.2 + 2)

private theorem field_value {n : ℕ} (mask : Mask n) (i : Fin (n*n)) :
    (fields mask).1[i.val] = [mask[i.val]] := by
  simp only [fields, tabulate_get, EncodedArrayStorage.readCallback]

private theorem fields_paid {n : ℕ} (mask : Mask n) :
    (fields mask).2 ≤ n*n*9 + arrayBound (n*n) :=
  tabulate_bound _ 9 (fun _ => le_rfl)

private theorem flatten_singletons (tape : Bits) :
    (tape.map fun bit => [bit]).flatten = tape := by
  induction tape with
  | nil => rfl
  | cons bit rest ih => simp [ih]

/-- Read the selected mask from the addressed table and emit one bit per pair. -/
def write {n : ℕ} (mask : Mask n) : Option (Bits × ℕ) := do
  let ready := fields mask
  let (words, located) ← AddressedVectorSetup.readMany [] ready.1 (List.finRange (n*n)) []
  pure (words.flatten, ready.2 + located + (2*(n*n)+1))

def budget (n : ℕ) : ℕ :=
  n*n*9 + arrayBound (n*n) +
    AddressedVectorSetup.readManyBudget (n*n) (n*n) (n*n+2) 1 + (2*(n*n)+1)

theorem write_spec {n : ℕ} (mask : Mask n) :
    ∃ paid ≤ budget n, write mask = some (mask.toList, paid) := by
  let ready := fields mask
  have wordsBound (i : Fin (n*n)) : (ready.1[i.val]).length ≤ 1 := by
    simp only [ready, field_value, List.length_cons, List.length_nil, Nat.zero_add, le_refl]
  have sizeBound : (n*n+1).size ≤ n*n+2 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
  obtain ⟨located, locatedPaid, readyRead⟩ :=
    AddressedVectorSetup.readMany_spec [] ready.1 (List.finRange (n*n)) []
      (B:=n*n+2) (W:=1) (by simp) sizeBound wordsBound
  have words : (List.finRange (n*n)).map (fun i => ready.1[i.val]) =
      mask.toList.map (fun bit => [bit]) := by
    have elements : List.ofFn (fun i : Fin (n*n) => mask[i.val]) = mask.toList := by
      rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
    rw [List.finRange, List.map_ofFn, ← elements, List.map_ofFn]
    congr 1
    exact funext (field_value mask)
  rw [List.length_finRange] at locatedPaid
  refine ⟨ready.2 + located + (2*(n*n)+1), ?_, ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add (fields_paid mask) locatedPaid) _
  · change (AddressedVectorSetup.readMany [] ready.1 (List.finRange (n*n)) []).bind
        (fun out => some (out.1.flatten, ready.2 + out.2 + (2*(n*n)+1))) = _
    rw [readyRead, Option.bind_some, words, flatten_singletons]

def read (n : ℕ) (bits : Bits) : Option (Mask n) :=
  if size : bits.length = n*n then
    some ⟨bits.toArray, by simpa using size⟩
  else none

theorem read_write {n : ℕ} (mask : Mask n) (bits : Bits) (paid : ℕ)
    (written : write mask = some (bits, paid)) : read n bits = some mask := by
  obtain ⟨cost, _, exactOutput⟩ := write_spec mask
  rw [written] at exactOutput
  have content : bits = mask.toList := congrArg Prod.fst (Option.some.inj exactOutput)
  rw [content]
  simp [read, Vector.toArray_toList]

end DirectedFlowCutGap.MeasuredCorridorMaskOutput
