import DirectedFlowCutGap.BitIndexedRecords

/-! Compute the exact charge of binary record lookup from the address and
bank extent. The successive predecessor charges telescope through the
number of one bits, including when the address contains leading zeros. -/
namespace DirectedFlowCutGap.IndexedReadCharge

open BinaryArithmetic

private theorem trim_ones (address : Bits) :
    (trim address).1.count true = address.count true := by
  induction address with
  | nil => rfl
  | cons bit rest ih =>
    cases kept : (trim rest).1 with
    | nil =>
      have empty : rest.count true = 0 := by simpa only [kept,List.count_nil] using ih.symm
      cases bit <;> simp [trim,kept,empty]
    | cons head tail =>
      calc
        _ = (bit::(trim rest).1).count true := by simp [trim,kept]
        _ = _ := by simp only [List.count_cons,ih]

private theorem ones_value (address : Bits) :
    address.count true = (value address).bits.count true := by
  have canonical := normal_bits (trim_spec address).1
  rw [(trim_spec address).2.1] at canonical
  rw [canonical,trim_ones]

private theorem pred_width (address : Bits) : (predCore address).1.length = address.length := by
  induction address with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp only [predCore,List.length_cons,ih]

private theorem zero_paid {address : Bits} (zero : value address = 0) :
    (isZero address).2 = 4*address.length+1 := by
  induction address with
  | nil => rfl
  | cons bit rest ih =>
    cases bit with
    | false =>
      have empty : value rest=0 := by
        simp only [value,Bool.toNat_false,Nat.zero_add] at zero
        omega
      simp only [isZero,List.length_cons,ih empty]
      omega
    | true =>
      simp only [value,Bool.toNat_true] at zero
      omega

private theorem positive_paid {address : Bits} (positive : 0 < value address) :
    (isZero address).2+(predCore address).2+4+12*address.count true =
      12*((predCore address).1.count true+2) := by
  induction address with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false =>
      have nonzero : 0 < value rest := by
        simp only [value,Bool.toNat_false,Nat.zero_add] at positive
        omega
      have recent := ih nonzero
      simp [isZero,predCore]
      omega
    | true => simp [isZero,predCore]; omega

private def total (extent : Nat) (address : Bits) : Nat :=
  let index := value address
  let visits := min index extent
  12*(2*visits+(index-visits).bits.count true)+
    if index < extent then 4*address.length+3 else 1

private theorem telescopes {A : Type} (records : List A) (address : Bits) :
    (BitIndexedRecords.read records address).2+12*address.count true = total records.length address := by
  induction records generalizing address with
  | nil =>
    have same := ones_value address
    simp only [BitIndexedRecords.read,total,List.length_nil,Nat.min_zero,Nat.mul_zero,Nat.zero_add,
      Nat.sub_zero,Nat.not_lt_zero,ite_false]
    omega
  | cons item rest ih =>
    by_cases empty : value address=0
    · have checked := (isZero_spec address).1.mpr empty
      have noOnes : address.count true=0 := by rw [ones_value,empty]; rfl
      simp [BitIndexedRecords.read,checked,total,empty,zero_paid empty,noOnes, Nat.add_assoc]
    · have positive := Nat.pos_of_ne_zero empty
      have checked : (isZero address).1 ≠ true := fun found => empty ((isZero_spec address).1.mp found)
      have lower := (predCore_spec address).1 positive
      have sameVisits : min (value address) (rest.length+1) =
          min (value (predCore address).1) rest.length+1 := by omega
      have residual : value address-(min (value (predCore address).1) rest.length+1) =
          value (predCore address).1-min (value (predCore address).1) rest.length := by omega
      have remaining : value address < rest.length+1 ↔ value (predCore address).1 < rest.length := by omega
      have paid := positive_paid positive
      have tail := ih (predCore address).1
      unfold total at tail
      dsimp only at tail
      simp only [BitIndexedRecords.read,ite_eq_right checked,total,List.length_cons,sameVisits,remaining]
      rw [residual,← pred_width address]
      omega

def charge (extent : Nat) (address : Bits) : Nat :=
  total extent address-12*address.count true

theorem charge_eq {A : Type} (records : List A) (address : Bits) :
    charge records.length address = (BitIndexedRecords.read records address).2 := by
  unfold charge
  have accounted := telescopes records address
  omega

def read {A : Type} (records : Array A) (address : Bits) : Option A × Nat :=
  (records[value address]?,charge records.size address)

theorem read_eq {A : Type} (records : Array A) (address : Bits) :
    read records address = BitIndexedRecords.read records.toList address := by
  apply Prod.ext
  · exact (BitIndexedRecords.array_read records address).symm
  · simpa only [read,Array.length_toList] using charge_eq records.toList address

end DirectedFlowCutGap.IndexedReadCharge
