import DirectedFlowCutGap.MachineSignedRationalNormalize
import DirectedFlowCutGap.MeasuredRationalRows

/-! Use the addressed normalizer on each quotient and difference in the
stored projection rows. The unreduced products and sums retain their ledger. -/
namespace DirectedFlowCutGap.MachineNormalizedProjectionRows

open BinaryArithmetic (Bits value mulCanonical)
open BinaryRational (Fraction StoredBounded)
open MeasuredRationalRows (Row)
open MeasuredSignedRational (SignedFraction negate)

/-- Unreduced scalar kernels and their exact word and width-sensitive fee contracts. -/
structure RawArithmetic where
  product : Bits → Bits → Bits × ℕ
  signedSum : BinarySigned.Signed → BinarySigned.Signed → BinarySigned.Signed × ℕ
  quotient : Fraction → Fraction → Fraction × ℕ
  productBudget : ℕ → ℕ
  sumBudget : ℕ → ℕ
  quotientBudget : ℕ → ℕ
  product_words : ∀ a b, (product a b).1 = (mulCanonical a b).1
  sum_words : ∀ a b, (signedSum a b).1 = (BinarySigned.add a b).1
  quotient_words : ∀ a b, (quotient a b).1 = (BinaryRational.div a b).1
  product_paid : ∀ {a b : Bits} {width : ℕ}, a.length ≤ width → b.length ≤ width →
    (product a b).2 ≤ productBudget width
  sum_paid : ∀ {a b : BinarySigned.Signed} {width : ℕ}, a.magnitude.length ≤ width → b.magnitude.length ≤ width →
    (signedSum a b).2 ≤ sumBudget width
  quotient_paid : ∀ {a b : Fraction} {width : ℕ}, StoredBounded a width → StoredBounded b width →
    (quotient a b).2 ≤ quotientBudget width

private def recordedRaw : RawArithmetic where
  product := mulCanonical
  signedSum := BinarySigned.add
  quotient := BinaryRational.div
  productBudget := fun width => 512*(width+1)^2
  sumBudget := fun width => 256*(width+2)
  quotientBudget := fun width => 2048*(width+1)^2
  product_words := fun _ _ => rfl
  sum_words := fun _ _ => rfl
  quotient_words := fun _ _ => rfl
  product_paid := fun a b => (BinaryArithmetic.canonical_charges a b).2
  sum_paid := fun a b => (BinarySigned.add_bounds a b).2
  quotient_paid := BinaryRational.div_charge

private def finish (raw : SignedFraction × ℕ) : SignedFraction × ℕ :=
  let normalized := MachineSignedRationalNormalize.reduce raw.1
  (normalized.1,raw.2+normalized.2)

private def divUsing (raw : RawArithmetic) (a b : SignedFraction) : SignedFraction × ℕ :=
  let parts := raw.quotient a.fields b.fields
  finish (⟨a.negative != b.negative,parts.1⟩,parts.2+2)

private theorem divUsing_words (raw : RawArithmetic) (a b : SignedFraction) :
    (divUsing raw a b).1 = (MeasuredSignedRational.div a b).1 := by
  change (MachineSignedRationalNormalize.reduce ⟨a.negative != b.negative,(raw.quotient a.fields b.fields).1⟩).1 = _
  rw [raw.quotient_words]
  exact MachineSignedRationalNormalize.reduce_words _

private def addRawUsing (raw : RawArithmetic) (a b : SignedFraction) : SignedFraction × ℕ :=
  let left := raw.product a.fields.num b.fields.den
  let right := raw.product b.fields.num a.fields.den
  let num := raw.signedSum ⟨a.negative,left.1⟩ ⟨b.negative,right.1⟩
  let den := raw.product a.fields.den b.fields.den
  let fraction : Fraction := ⟨num.1.magnitude,den.1,by
    change 0 < value (raw.product a.fields.den b.fields.den).1
    rw [raw.product_words,(BinaryArithmetic.canonical_values _ _).2.1]
    exact Nat.mul_pos a.fields.den_pos b.fields.den_pos⟩
  (⟨num.1.negative,fraction⟩,left.2+right.2+num.2+den.2+12)

private theorem addRawUsing_words (raw : RawArithmetic) (a b : SignedFraction) :
    (addRawUsing raw a b).1 = (addRawUsing recordedRaw a b).1 := by
  simp only [addRawUsing,raw.product_words,raw.sum_words,recordedRaw]

private def subUsing (raw : RawArithmetic) (a b : SignedFraction) : SignedFraction × ℕ :=
  let reached := finish (addRawUsing raw a (negate b))
  (reached.1,reached.2+1)

private theorem subUsing_words (raw : RawArithmetic) (a b : SignedFraction) :
    (subUsing raw a b).1 = (MeasuredSignedRational.sub a b).1 := by
  change (MachineSignedRationalNormalize.reduce (addRawUsing raw a (negate b)).1).1 =
    (MeasuredSignedRational.reduce (addRawUsing recordedRaw a (negate b)).1).1
  rw [addRawUsing_words]
  exact MachineSignedRationalNormalize.reduce_words _

def stepBudgetUsing (raw : RawArithmetic) (width : ℕ) : ℕ :=
  raw.quotientBudget width+3*raw.productBudget width+raw.sumBudget (3*width+1)+16+
    MachineRationalNormalize.budget (3*width+2)

private theorem stored_decode {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    (BinaryRational.decode q).Bounded width :=
  ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fits.1),
    (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fits.2)⟩

private theorem divUsing_paid (raw : RawArithmetic) {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    (divUsing raw a b).2 ≤ stepBudgetUsing raw width := by
  let parts := raw.quotient a.fields b.fields
  have bound : StoredBounded parts.1 (3*width+2) := by
    change StoredBounded (raw.quotient a.fields b.fields).1 _
    rw [raw.quotient_words]
    exact BinaryFractionalWalkBounds.stored_mono (BinaryRational.div_stored_bounded
      (stored_decode aFit) (stored_decode bFit)) (by omega)
  let signed : SignedFraction := ⟨a.negative != b.negative,parts.1⟩
  have normalized := (MachineSignedRationalNormalize.reduce_paid (q:=signed) bound).2
  have divided : parts.2 ≤ raw.quotientBudget width := raw.quotient_paid aFit bFit
  change parts.2+2+(MachineSignedRationalNormalize.reduce signed).2 ≤ _
  unfold stepBudgetUsing
  omega

private theorem product_length {xs ys : Bits} {width : ℕ}
    (xFit : xs.length ≤ width) (yFit : ys.length ≤ width) :
    (mulCanonical xs ys).1.length ≤ 3*width+1 := by
  have trim := (BinaryArithmetic.trim_spec (BinaryArithmetic.mul xs ys).1).2.2.1
  have mul := (BinaryArithmetic.mul_spec xs ys).2.1
  change (BinaryArithmetic.trim (BinaryArithmetic.mul xs ys).1).1.length ≤ _
  omega

private theorem rawUsing_bounds (raw : RawArithmetic) {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    StoredBounded (addRawUsing raw a b).1.fields (3*width+2) ∧
      (addRawUsing raw a b).2 ≤ 3*raw.productBudget width+raw.sumBudget (3*width+1)+12 := by
  let left := raw.product a.fields.num b.fields.den
  let right := raw.product b.fields.num a.fields.den
  let den := raw.product a.fields.den b.fields.den
  have leftFee : left.2 ≤ raw.productBudget width := raw.product_paid aFit.1 bFit.2
  have rightFee : right.2 ≤ raw.productBudget width := raw.product_paid bFit.1 aFit.2
  have denFee : den.2 ≤ raw.productBudget width := raw.product_paid aFit.2 bFit.2
  have leftLen : left.1.length ≤ 3*width+1 := by
    change (raw.product _ _).1.length ≤ _
    rw [raw.product_words]
    exact product_length aFit.1 bFit.2
  have rightLen : right.1.length ≤ 3*width+1 := by
    change (raw.product _ _).1.length ≤ _
    rw [raw.product_words]
    exact product_length bFit.1 aFit.2
  have denLen : den.1.length ≤ 3*width+1 := by
    change (raw.product _ _).1.length ≤ _
    rw [raw.product_words]
    exact product_length aFit.2 bFit.2
  let x : BinarySigned.Signed := ⟨a.negative,left.1⟩
  let y : BinarySigned.Signed := ⟨b.negative,right.1⟩
  have sumFee : (raw.signedSum x y).2 ≤ raw.sumBudget (3*width+1) := raw.sum_paid leftLen rightLen
  have sumLen : (raw.signedSum x y).1.magnitude.length ≤ 3*width+2 := by
    rw [raw.sum_words]
    exact (BinarySigned.add_bounds (a:=x) (b:=y) leftLen rightLen).1
  refine ⟨⟨sumLen,denLen.trans (Nat.le_succ _)⟩,?_⟩
  change left.2+right.2+(raw.signedSum x y).2+den.2+12 ≤ _
  omega

private theorem subUsing_paid (raw : RawArithmetic) {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    (subUsing raw a b).2 ≤ stepBudgetUsing raw width := by
  obtain ⟨field,fee⟩ := rawUsing_bounds raw (b:=negate b) aFit bFit
  have normalized := (MachineSignedRationalNormalize.reduce_paid field).2
  change (addRawUsing raw a (negate b)).2+
    (MachineSignedRationalNormalize.reduce (addRawUsing raw a (negate b)).1).2+1 ≤ _
  unfold stepBudgetUsing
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

def endpointUsing (raw : RawArithmetic) {n : ℕ} (row : Row (n+1)) : Row n × ℕ :=
  let pivot := row.coeff.get 0
  makeRow (fun i => divUsing raw (negate (row.coeff.get i.succ)) pivot) (divUsing raw (negate row.constant) pivot)

def differenceUsing (raw : RawArithmetic) {n : ℕ} (a b : Row n) : Row n × ℕ :=
  makeRow (fun i => subUsing raw (a.coeff.get i) (b.coeff.get i)) (subUsing raw a.constant b.constant)

private theorem same_row {n : ℕ} {a b : Row n} (coeff : a.coeff = b.coeff)
    (constant : a.constant = b.constant) : a = b := by
  cases a
  cases b
  simp_all

set_option maxHeartbeats 600000 in
theorem endpointUsing_words (raw : RawArithmetic) {n : ℕ} (row : Row (n+1)) :
    (endpointUsing raw row).1 = (MeasuredRationalRows.endpoint row).1 := by
  let pivot := row.coeff.get 0
  let current := fun j : Fin n => divUsing raw (negate (row.coeff.get j.succ)) pivot
  let prior := fun j : Fin n => MeasuredSignedRational.div (negate (row.coeff.get j.succ)) pivot
  have head : (endpointUsing raw row).1.constant = (MeasuredRationalRows.endpoint row).1.constant :=
    divUsing_words raw (negate row.constant) pivot
  apply same_row _ head
  apply Vector.ext
  intro i valid
  change ((Vector.ofFn current).map Prod.fst)[i] = ((Vector.ofFn prior).map Prod.fst)[i]
  simp only [Vector.getElem_map,Vector.getElem_ofFn,current,prior,divUsing_words]

set_option maxHeartbeats 600000 in
theorem differenceUsing_words (raw : RawArithmetic) {n : ℕ} (a b : Row n) :
    (differenceUsing raw a b).1 = (MeasuredRationalRows.sub a b).1 := by
  let current := fun j : Fin n => subUsing raw (a.coeff.get j) (b.coeff.get j)
  let prior := fun j : Fin n => MeasuredSignedRational.sub (a.coeff.get j) (b.coeff.get j)
  have head : (differenceUsing raw a b).1.constant = (MeasuredRationalRows.sub a b).1.constant :=
    subUsing_words raw a.constant b.constant
  apply same_row _ head
  apply Vector.ext
  intro i valid
  change ((Vector.ofFn current).map Prod.fst)[i] = ((Vector.ofFn prior).map Prod.fst)[i]
  simp only [Vector.getElem_map,Vector.getElem_ofFn,current,prior,subUsing_words]

theorem endpointUsing_bounds (raw : RawArithmetic) {n width : ℕ} {row : Row (n+1)} (fits : row.Fits width) :
    (endpointUsing raw row).1.Fits (3*width+2) ∧ (endpointUsing raw row).2 ≤ (n+1)*stepBudgetUsing raw width := by
  refine ⟨?_,?_⟩
  · rw [endpointUsing_words]
    exact (MeasuredRationalRows.endpoint_bounds fits).1
  · exact row_paid _ _ _ (fun i => divUsing_paid raw (a:=negate (row.coeff.get i.succ)) (fits.2 i.succ) (fits.2 0))
      (divUsing_paid raw (a:=negate row.constant) fits.1 (fits.2 0))

theorem differenceUsing_bounds (raw : RawArithmetic) {n width : ℕ} {a b : Row n} (aFit : a.Fits width) (bFit : b.Fits width) :
    (differenceUsing raw a b).1.Fits (3*width+2) ∧ (differenceUsing raw a b).2 ≤ (n+1)*stepBudgetUsing raw width := by
  refine ⟨?_,?_⟩
  · rw [differenceUsing_words]
    exact (MeasuredRationalRows.sub_bounds aFit bFit).1
  · exact row_paid _ _ _ (fun i => subUsing_paid raw (aFit.2 i) (bFit.2 i)) (subUsing_paid raw aFit.1 bFit.1)

def endpoint {n : ℕ} (row : Row (n+1)) := endpointUsing recordedRaw row
def difference {n : ℕ} (a b : Row n) := differenceUsing recordedRaw a b
def stepBudget (width : ℕ) : ℕ :=
  4096*(width+1)^2+16+MachineRationalNormalize.budget (3*width+2)

theorem legacy_stepBudget_eq (width : ℕ) : stepBudget width =
    4096*(width+1)^2+16+MachineRationalNormalize.budget (3*width+2) := rfl

private theorem stored_width_positive {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    1 ≤ width := by
  have nonempty : q.den ≠ [] := by
    intro empty
    have positive := q.den_pos
    rw [empty] at positive
    exact (Nat.lt_irrefl 0) positive
  exact (List.length_pos_iff.mpr nonempty).trans_le fits.2

private theorem recorded_budget_le {width : ℕ} (positive : 1 ≤ width) :
    stepBudgetUsing recordedRaw width ≤ stepBudget width := by
  unfold stepBudgetUsing stepBudget
  dsimp only [recordedRaw]
  have linear : 768 ≤ 512*(width+1) := by omega
  nlinarith [Nat.mul_le_mul_right (width+1) linear]

theorem endpoint_words {n : ℕ} (row : Row (n+1)) : (endpoint row).1 = (MeasuredRationalRows.endpoint row).1 :=
  endpointUsing_words recordedRaw row

theorem difference_words {n : ℕ} (a b : Row n) : (difference a b).1 = (MeasuredRationalRows.sub a b).1 :=
  differenceUsing_words recordedRaw a b

theorem endpoint_bounds {n width : ℕ} {row : Row (n+1)} (fits : row.Fits width) :
    (endpoint row).1.Fits (3*width+2) ∧ (endpoint row).2 ≤ (n+1)*stepBudget width := by
  obtain ⟨fields,work⟩ := endpointUsing_bounds recordedRaw fits
  exact ⟨fields,work.trans (Nat.mul_le_mul_left (n+1) (recorded_budget_le (stored_width_positive fits.1)))⟩

theorem difference_bounds {n width : ℕ} {a b : Row n} (aFit : a.Fits width) (bFit : b.Fits width) :
    (difference a b).1.Fits (3*width+2) ∧ (difference a b).2 ≤ (n+1)*stepBudget width := by
  obtain ⟨fields,work⟩ := differenceUsing_bounds recordedRaw aFit bFit
  exact ⟨fields,work.trans (Nat.mul_le_mul_left (n+1) (recorded_budget_le (stored_width_positive aFit.1)))⟩

end DirectedFlowCutGap.MachineNormalizedProjectionRows
