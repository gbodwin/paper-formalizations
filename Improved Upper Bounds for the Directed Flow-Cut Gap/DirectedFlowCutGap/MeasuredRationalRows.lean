import DirectedFlowCutGap.MeasuredSignedRational
import DirectedFlowCutGap.RationalFourierMotzkin

/-! Binary implementations of the affine row operations used in exact
elimination. The counter adds the measured signed rational scalar charges. -/
namespace DirectedFlowCutGap.MeasuredRationalRows

open MeasuredSignedRational (SignedFraction)
open BinaryRational (StoredBounded)

structure Row (n : Nat) where
  coeff : Vector SignedFraction n
  constant : SignedFraction

def Row.decode {n : Nat} (r : Row n) : RationalFourierMotzkin.Row n :=
  ⟨fun i => MeasuredSignedRational.decode (r.coeff.get i),MeasuredSignedRational.decode r.constant⟩

def Row.Fits {n : Nat} (r : Row n) (B : Nat) : Prop :=
  StoredBounded r.constant.fields B ∧ ∀ i, StoredBounded (r.coeff.get i).fields B

private def materialize {n : Nat} (atIndex : Fin n → SignedFraction × Nat) : Vector SignedFraction n × Nat :=
  let slots := Vector.ofFn atIndex
  (slots.map Prod.fst,(slots.toList.map Prod.snd).sum)

private theorem materialize_value {n : Nat} (atIndex : Fin n → SignedFraction × Nat) (i : Fin n) :
    (materialize atIndex).1.get i = (atIndex i).1 := by
  change ((Vector.ofFn atIndex).map Prod.fst)[i.val] = _
  simp only [Vector.getElem_map,Vector.getElem_ofFn]

private theorem lengthSumBound (fees : List Nat) (cap : Nat) (fits : ∀ fee ∈ fees, fee ≤ cap) :
    fees.sum ≤ fees.length*cap := by
  induction fees with
  | nil => simp
  | cons fee rest ih =>
    have head := fits fee List.mem_cons_self
    have tail := ih (fun each member => fits each (List.mem_cons_of_mem _ member))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem materialize_paid {n : Nat} (atIndex : Fin n → SignedFraction × Nat) (cap : Nat)
    (fits : ∀ i, (atIndex i).2 ≤ cap) : (materialize atIndex).2 ≤ n*cap := by
  let slots := Vector.ofFn atIndex
  have length : (slots.toList.map Prod.snd).length = n := by simp
  refine (lengthSumBound (slots.toList.map Prod.snd) cap ?_).trans_eq (congrArg (fun k => k*cap) length)
  intro each member
  have listed : each ∈ (List.ofFn atIndex).map Prod.snd := by
    simpa only [slots,Vector.toList_ofFn] using member
  obtain ⟨entry,entryMember,rfl⟩ := List.mem_map.mp listed
  obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp entryMember
  exact fits i

/-- Encode the signed rational fields once and keep the conversion charge. -/
def encode {n : Nat} (r : RationalFourierMotzkin.Row n) : Row n × Nat :=
  let coeff := materialize (fun i => MeasuredSignedRational.encode (r.coeff i))
  let constant := MeasuredSignedRational.encode r.constant
  (⟨coeff.1,constant.1⟩,coeff.2+constant.2)

theorem encode_value {n : Nat} (r : RationalFourierMotzkin.Row n) : (encode r).1.decode = r := by
  cases r
  simp only [encode,Row.decode,materialize_value,MeasuredSignedRational.encode_value]

def encodeBudget (n B : Nat) : Nat := (n+1)*(32*(B+1)^2+9)

theorem encode_bounds {n a : Nat} {r : RationalFourierMotzkin.Row n} (fit : r.Bounded a) :
    (encode r).1.Fits a.size ∧ (encode r).2 ≤ encodeBudget n a.size := by
  let lane := fun i => MeasuredSignedRational.encode (r.coeff i)
  have bound (q : ℚ) (limited : RationalEliminationScalarBounds.Bounded a q) :=
    MeasuredSignedRational.encode_bounds (Nat.size_le_size limited.1) (Nat.size_le_size limited.2)
  have constant := bound r.constant fit.1
  have paid := materialize_paid lane _ (fun i => (bound (r.coeff i) (fit.2 i)).2)
  refine ⟨⟨constant.1,fun i => ?_⟩,?_⟩
  · change StoredBounded ((materialize lane).1.get i).fields _
    rw [materialize_value]
    exact (bound (r.coeff i) (fit.2 i)).1
  · exact (Nat.add_le_add paid constant.2).trans_eq (by simp only [encodeBudget,Nat.add_mul,Nat.one_mul])

/-- Divide the negated tail of the row by its pivot. -/
def endpoint {n : Nat} (r : Row (n+1)) : Row n × Nat :=
  let pivot := r.coeff.get 0
  let coeff := materialize (fun i : Fin n =>
    MeasuredSignedRational.div (MeasuredSignedRational.negate (r.coeff.get i.succ)) pivot)
  let constant := MeasuredSignedRational.div (MeasuredSignedRational.negate r.constant) pivot
  (⟨coeff.1,constant.1⟩,coeff.2+constant.2)

theorem endpoint_value {n : Nat} (r : Row (n+1)) :
    (endpoint r).1.decode = ⟨fun i => -r.decode.coeff i.succ/r.decode.coeff 0,
      -r.decode.constant/r.decode.coeff 0⟩ := by
  simp only [endpoint,Row.decode,materialize_value,MeasuredSignedRational.div_value,MeasuredSignedRational.negate_value]

theorem endpoint_bounds {n B : Nat} {r : Row (n+1)} (fit : r.Fits B) :
    (endpoint r).1.Fits (3*B+2) ∧ (endpoint r).2 ≤ (n+1)*MeasuredSignedRational.stepBudget B := by
  let pivot := r.coeff.get 0
  let lane := fun i : Fin n => MeasuredSignedRational.div (MeasuredSignedRational.negate (r.coeff.get i.succ)) pivot
  have each (i : Fin n) := MeasuredSignedRational.div_bounds
    (a := MeasuredSignedRational.negate (r.coeff.get i.succ)) (fit.2 i.succ) (fit.2 0)
  have constant := MeasuredSignedRational.div_bounds (a := MeasuredSignedRational.negate r.constant) fit.1 (fit.2 0)
  have paid := materialize_paid lane _ (fun i => (each i).2)
  refine ⟨⟨constant.1,fun i => ?_⟩,?_⟩
  · change StoredBounded ((materialize lane).1.get i).fields _
    rw [materialize_value]
    exact (each i).1
  · exact (Nat.add_le_add paid constant.2).trans_eq (by rw [Nat.add_mul,Nat.one_mul])

def sub {n : Nat} (r s : Row n) : Row n × Nat :=
  let coeff := materialize (fun i => MeasuredSignedRational.sub (r.coeff.get i) (s.coeff.get i))
  let constant := MeasuredSignedRational.sub r.constant s.constant
  (⟨coeff.1,constant.1⟩,coeff.2+constant.2)

theorem sub_value {n : Nat} (r s : Row n) :
    (sub r s).1.decode = ⟨fun i => r.decode.coeff i-s.decode.coeff i,r.decode.constant-s.decode.constant⟩ := by
  simp only [sub,Row.decode,materialize_value,MeasuredSignedRational.sub_value]

theorem sub_bounds {n B : Nat} {r s : Row n} (left : r.Fits B) (right : s.Fits B) :
    (sub r s).1.Fits (3*B+2) ∧ (sub r s).2 ≤ (n+1)*MeasuredSignedRational.stepBudget B := by
  let lane := fun i => MeasuredSignedRational.sub (r.coeff.get i) (s.coeff.get i)
  have each (i : Fin n) := MeasuredSignedRational.sub_bounds (left.2 i) (right.2 i)
  have constant := MeasuredSignedRational.sub_bounds left.1 right.1
  have paid := materialize_paid lane _ (fun i => (each i).2)
  refine ⟨⟨constant.1,fun i => ?_⟩,?_⟩
  · change StoredBounded ((materialize lane).1.get i).fields _
    rw [materialize_value]
    exact (each i).1
  · exact (Nat.add_le_add paid constant.2).trans_eq (by rw [Nat.add_mul,Nat.one_mul])

private def sumTerms {n : Nat} (r : Row n) (x : Vector SignedFraction n) : List (Fin n) → SignedFraction × Nat
  | [] => (MeasuredSignedRational.zero,0)
  | i::rest =>
    let product := MeasuredSignedRational.mul (r.coeff.get i) (x.get i)
    let tail := sumTerms r x rest
    let out := MeasuredSignedRational.add product.1 tail.1
    (out.1,product.2+tail.2+out.2)

private theorem sumTerms_value {n : Nat} (r : Row n) (x : Vector SignedFraction n) (indices : List (Fin n)) :
    MeasuredSignedRational.decode (sumTerms r x indices).1 =
      (indices.map fun i => r.decode.coeff i * MeasuredSignedRational.decode (x.get i)).sum := by
  induction indices with
  | nil => exact MeasuredSignedRational.zero_value
  | cons i rest ih =>
    simp only [sumTerms,MeasuredSignedRational.add_value,MeasuredSignedRational.mul_value,ih,List.map_cons,List.sum_cons]
    rfl

def eval {n : Nat} (r : Row n) (x : Vector SignedFraction n) : SignedFraction × Nat :=
  let sum := sumTerms r x (List.finRange n)
  let out := MeasuredSignedRational.add r.constant sum.1
  (out.1,sum.2+out.2)

theorem eval_value {n : Nat} (r : Row n) (x : Vector SignedFraction n) :
    MeasuredSignedRational.decode (eval r x).1 = r.decode.eval (fun i => MeasuredSignedRational.decode (x.get i)) := by
  simp only [eval,MeasuredSignedRational.add_value,sumTerms_value,RationalFourierMotzkin.Row.eval,Row.decode]
  congr 1

private def zeroBits : Nat := 1

private def sumWidth (B : Nat) : Nat → Nat
  | 0 => zeroBits
  | k+1 => 3*(max (3*B+2) (sumWidth B k))+2

private def sumBudget (B : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => MeasuredSignedRational.stepBudget B + sumBudget B k +
      MeasuredSignedRational.stepBudget (max (3*B+2) (sumWidth B k))

private theorem widen {q : SignedFraction} {B C : Nat} (fit : StoredBounded q.fields B) (le : B ≤ C) :
    StoredBounded q.fields C := ⟨fit.1.trans le,fit.2.trans le⟩

private theorem sumTerms_bounds {n B : Nat} {r : Row n} {x : Vector SignedFraction n} (fit : r.Fits B)
    (point : ∀ i, StoredBounded (x.get i).fields B) (indices : List (Fin n)) :
    StoredBounded (sumTerms r x indices).1.fields (sumWidth B indices.length) ∧
      (sumTerms r x indices).2 ≤ sumBudget B indices.length := by
  induction indices with
  | nil =>
    simp only [sumTerms,List.length_nil,sumWidth,zeroBits,sumBudget]
    exact ⟨⟨by decide,by decide⟩,Nat.le_refl _⟩
  | cons i rest ih =>
    have product := MeasuredSignedRational.mul_bounds (fit.2 i) (point i)
    have last := widen ih.1 (Nat.le_max_right (3*B+2) (sumWidth B rest.length))
    have first := widen product.1 (Nat.le_max_left (3*B+2) (sumWidth B rest.length))
    have added := MeasuredSignedRational.add_bounds first last
    exact ⟨added.1,Nat.add_le_add (Nat.add_le_add product.2 ih.2) added.2⟩

/-- The intermediate scalar width for a row evaluation with at most `n`
coordinate products. -/
def evalWidth (n B : Nat) : Nat := 3*(max B (sumWidth B n))+2

def evalBudget (n B : Nat) : Nat :=
  sumBudget B n + MeasuredSignedRational.stepBudget (max B (sumWidth B n))

theorem eval_bounds {n B : Nat} {r : Row n} {x : Vector SignedFraction n} (fit : r.Fits B)
    (point : ∀ i, StoredBounded (x.get i).fields B) :
    StoredBounded (eval r x).1.fields (evalWidth n B) ∧ (eval r x).2 ≤ evalBudget n B := by
  have sum := sumTerms_bounds fit point (List.finRange n)
  simp only [List.length_finRange] at sum
  have first := widen fit.1 (Nat.le_max_left B (sumWidth B n))
  have last := widen sum.1 (Nat.le_max_right B (sumWidth B n))
  have added := MeasuredSignedRational.add_bounds first last
  exact ⟨added.1,Nat.add_le_add sum.2 added.2⟩

private theorem sumWidth_mono (n : Nat) {B C : Nat} (width : B ≤ C) : sumWidth B n ≤ sumWidth C n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have operand : 3*B+2 ≤ 3*C+2 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (max_le_max operand ih)) 2

theorem evalWidth_mono (n : Nat) {B C : Nat} (width : B ≤ C) : evalWidth n B ≤ evalWidth n C :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 3 (max_le_max width (sumWidth_mono n width))) 2

private theorem sumBudget_mono (n : Nat) {B C : Nat} (width : B ≤ C) : sumBudget B n ≤ sumBudget C n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have operand : 3*B+2 ≤ 3*C+2 := by omega
    exact Nat.add_le_add (Nat.add_le_add (MeasuredSignedRational.stepBudget_mono width) ih)
      (MeasuredSignedRational.stepBudget_mono (max_le_max operand (sumWidth_mono n width)))

theorem evalBudget_mono (n : Nat) {B C : Nat} (width : B ≤ C) : evalBudget n B ≤ evalBudget n C :=
  Nat.add_le_add (sumBudget_mono n width)
    (MeasuredSignedRational.stepBudget_mono (max_le_max width (sumWidth_mono n width)))

end DirectedFlowCutGap.MeasuredRationalRows
