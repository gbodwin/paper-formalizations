import DirectedFlowCutGap.MachineSignedRationalNormalize
import DirectedFlowCutGap.MeasuredRationalRows

/-! Use the addressed normalizer on each quotient and difference in the
stored projection rows. The unreduced products and sums retain their ledger. -/
namespace DirectedFlowCutGap.MachineNormalizedProjectionRows

open BinaryArithmetic (Bits value mulCanonical)
open BinaryRational (Fraction StoredBounded)
open MeasuredRationalRows (Row)
open MeasuredSignedRational (SignedFraction negate)

private def finish (raw : SignedFraction × ℕ) : SignedFraction × ℕ :=
  let normalized := MachineSignedRationalNormalize.reduce raw.1
  (normalized.1,raw.2+normalized.2)

private def div (a b : SignedFraction) : SignedFraction × ℕ :=
  let raw := BinaryRational.div a.fields b.fields
  finish (⟨a.negative != b.negative,raw.1⟩,raw.2+2)

private theorem div_words (a b : SignedFraction) : (div a b).1 = (MeasuredSignedRational.div a b).1 := by
  change (MachineSignedRationalNormalize.reduce _).1 = (MeasuredSignedRational.reduce _).1
  exact MachineSignedRationalNormalize.reduce_words _

private def addRaw (a b : SignedFraction) : SignedFraction × ℕ :=
  let left := mulCanonical a.fields.num b.fields.den
  let right := mulCanonical b.fields.num a.fields.den
  let num := BinarySigned.add ⟨a.negative,left.1⟩ ⟨b.negative,right.1⟩
  let den := mulCanonical a.fields.den b.fields.den
  let fraction : Fraction := ⟨num.1.magnitude,den.1,by
    rw [(BinaryArithmetic.canonical_values _ _).2.1]
    exact Nat.mul_pos a.fields.den_pos b.fields.den_pos⟩
  (⟨num.1.negative,fraction⟩,left.2+right.2+num.2+den.2+12)

private def sub (a b : SignedFraction) : SignedFraction × ℕ :=
  let reached := finish (addRaw a (negate b))
  (reached.1,reached.2+1)

private theorem sub_words (a b : SignedFraction) : (sub a b).1 = (MeasuredSignedRational.sub a b).1 := by
  change (MachineSignedRationalNormalize.reduce (addRaw a (negate b)).1).1 =
    (MeasuredSignedRational.reduce (addRaw a (negate b)).1).1
  exact MachineSignedRationalNormalize.reduce_words _

def stepBudget (width : ℕ) : ℕ :=
  4096*(width+1)^2+16+MachineRationalNormalize.budget (3*width+2)

private theorem stored_decode {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    (BinaryRational.decode q).Bounded width :=
  ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fits.1),
    (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fits.2)⟩

private theorem div_paid {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    (div a b).2 ≤ stepBudget width := by
  let raw := BinaryRational.div a.fields b.fields
  have bound : StoredBounded raw.1 (3*width+2) :=
    BinaryFractionalWalkBounds.stored_mono (BinaryRational.div_stored_bounded (stored_decode aFit)
      (stored_decode bFit)) (by omega)
  let signed : SignedFraction := ⟨a.negative != b.negative,raw.1⟩
  have normalized := (MachineSignedRationalNormalize.reduce_paid (q:=signed) bound).2
  have divided : raw.2 ≤ 2048*(width+1)^2 := BinaryRational.div_charge aFit bFit
  change raw.2+2+(MachineSignedRationalNormalize.reduce signed).2 ≤ _
  unfold stepBudget
  omega

private theorem product_length {xs ys : Bits} {width : ℕ}
    (xFit : xs.length ≤ width) (yFit : ys.length ≤ width) :
    (mulCanonical xs ys).1.length ≤ 3*width+1 := by
  have trim := (BinaryArithmetic.trim_spec (BinaryArithmetic.mul xs ys).1).2.2.1
  have mul := (BinaryArithmetic.mul_spec xs ys).2.1
  change (BinaryArithmetic.trim (BinaryArithmetic.mul xs ys).1).1.length ≤ _
  omega

private theorem raw_bounds {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    StoredBounded (addRaw a b).1.fields (3*width+2) ∧ (addRaw a b).2 ≤ 4096*(width+1)^2+12 := by
  have left := (BinaryArithmetic.canonical_charges aFit.1 bFit.2).2
  have right := (BinaryArithmetic.canonical_charges bFit.1 aFit.2).2
  have den := (BinaryArithmetic.canonical_charges aFit.2 bFit.2).2
  have numerator := BinarySigned.add_bounds
    (a:=⟨a.negative,(mulCanonical a.fields.num b.fields.den).1⟩)
    (b:=⟨b.negative,(mulCanonical b.fields.num a.fields.den).1⟩)
    (product_length aFit.1 bFit.2) (product_length bFit.1 aFit.2)
  refine ⟨⟨numerator.1,(product_length aFit.2 bFit.2).trans (Nat.le_succ _)⟩,?_⟩
  simp only [addRaw]
  have linear : 256*(3*width+1+2) ≤ 2560*(width+1)^2 := by nlinarith
  omega

private theorem sub_paid {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    (sub a b).2 ≤ stepBudget width := by
  obtain ⟨field,fee⟩ := raw_bounds (b:=negate b) aFit bFit
  have normalized := (MachineSignedRationalNormalize.reduce_paid field).2
  change (addRaw a (negate b)).2+(MachineSignedRationalNormalize.reduce (addRaw a (negate b)).1).2+1 ≤ _
  unfold stepBudget
  omega

private def makeRow {n : ℕ} (lane : Fin n → SignedFraction × ℕ) (constant : SignedFraction × ℕ) : Row n × ℕ :=
  let lanes := Vector.ofFn lane
  (⟨lanes.map Prod.fst,constant.1⟩,(lanes.toList.map Prod.snd).sum+constant.2)

private theorem fee_bound (fees : List ℕ) (cap : ℕ) (fits : ∀ fee ∈ fees, fee ≤ cap) :
    fees.sum ≤ fees.length*cap := by
  induction fees with
  | nil => simp
  | cons fee rest prior =>
    have head := fits fee List.mem_cons_self
    have tail := prior (fun each member => fits each (List.mem_cons_of_mem fee member))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem row_paid {n : ℕ} (lane : Fin n → SignedFraction × ℕ) (constant : SignedFraction × ℕ)
    (cap : ℕ) (fits : ∀ i, (lane i).2 ≤ cap) (last : constant.2 ≤ cap) :
    (makeRow lane constant).2 ≤ (n+1)*cap := by
  let fees := (List.ofFn lane).map Prod.snd
  have fee : fees.sum ≤ n*cap := by
    have bounds := fee_bound fees cap (fun each member => by
      obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inside
      exact fits i)
    simpa only [fees,List.length_map,List.length_ofFn] using bounds
  change ((Vector.ofFn lane).toList.map Prod.snd).sum+constant.2 ≤ _
  rw [Vector.toList_ofFn,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add fee last

def endpoint {n : ℕ} (row : Row (n+1)) : Row n × ℕ :=
  let pivot := row.coeff.get 0
  makeRow (fun i => div (negate (row.coeff.get i.succ)) pivot) (div (negate row.constant) pivot)

def difference {n : ℕ} (a b : Row n) : Row n × ℕ :=
  makeRow (fun i => sub (a.coeff.get i) (b.coeff.get i)) (sub a.constant b.constant)

private theorem same_row {n : ℕ} {a b : Row n} (coeff : a.coeff = b.coeff)
    (constant : a.constant = b.constant) : a = b := by
  cases a
  cases b
  simp_all

set_option maxHeartbeats 600000 in
theorem endpoint_words {n : ℕ} (row : Row (n+1)) : (endpoint row).1 = (MeasuredRationalRows.endpoint row).1 := by
  let pivot := row.coeff.get 0
  let current := fun j : Fin n => div (negate (row.coeff.get j.succ)) pivot
  let prior := fun j : Fin n => MeasuredSignedRational.div (negate (row.coeff.get j.succ)) pivot
  have head : (endpoint row).1.constant = (MeasuredRationalRows.endpoint row).1.constant :=
    div_words (negate row.constant) pivot
  apply same_row _ head
  apply Vector.ext
  intro i valid
  change ((Vector.ofFn current).map Prod.fst)[i] = ((Vector.ofFn prior).map Prod.fst)[i]
  simp only [Vector.getElem_map,Vector.getElem_ofFn,current,prior,div_words]

set_option maxHeartbeats 600000 in
theorem difference_words {n : ℕ} (a b : Row n) : (difference a b).1 = (MeasuredRationalRows.sub a b).1 := by
  let current := fun j : Fin n => sub (a.coeff.get j) (b.coeff.get j)
  let prior := fun j : Fin n => MeasuredSignedRational.sub (a.coeff.get j) (b.coeff.get j)
  have head : (difference a b).1.constant = (MeasuredRationalRows.sub a b).1.constant :=
    sub_words a.constant b.constant
  apply same_row _ head
  apply Vector.ext
  intro i valid
  change ((Vector.ofFn current).map Prod.fst)[i] = ((Vector.ofFn prior).map Prod.fst)[i]
  simp only [Vector.getElem_map,Vector.getElem_ofFn,current,prior,sub_words]

theorem endpoint_bounds {n width : ℕ} {row : Row (n+1)} (fits : row.Fits width) :
    (endpoint row).1.Fits (3*width+2) ∧ (endpoint row).2 ≤ (n+1)*stepBudget width := by
  refine ⟨?_,?_⟩
  · rw [endpoint_words]
    exact (MeasuredRationalRows.endpoint_bounds fits).1
  · exact row_paid _ _ _ (fun i => div_paid (a:=negate (row.coeff.get i.succ)) (fits.2 i.succ) (fits.2 0))
      (div_paid (a:=negate row.constant) fits.1 (fits.2 0))

theorem difference_bounds {n width : ℕ} {a b : Row n} (aFit : a.Fits width) (bFit : b.Fits width) :
    (difference a b).1.Fits (3*width+2) ∧ (difference a b).2 ≤ (n+1)*stepBudget width := by
  refine ⟨?_,?_⟩
  · rw [difference_words]
    exact (MeasuredRationalRows.sub_bounds aFit bFit).1
  · exact row_paid _ _ _ (fun i => sub_paid (aFit.2 i) (bFit.2 i)) (sub_paid aFit.1 bFit.1)

end DirectedFlowCutGap.MachineNormalizedProjectionRows
