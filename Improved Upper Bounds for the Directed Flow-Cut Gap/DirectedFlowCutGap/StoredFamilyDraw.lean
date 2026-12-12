import DirectedFlowCutGap.StoredFamilyPolynomial

/-! Substitute the addressed word query at the reached sample. Keep the
same binary counts, rejection attempts, default, and unread tape. -/
namespace DirectedFlowCutGap.StoredFamilyDraw

open BinaryArithmetic BinaryFamilyAccess
open BinaryRejectionAttempt (run)
open BinaryFamilyDraw (count_bound draw_relative)
open BinaryNaturalView (encode_value)
open StoredFamilyQuery (query)
open StoredFamilyPolynomial (size)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def pick (xs : List Bits) (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    Option ((Bits × Bool) × EncodedSolverBits.Tape) × ℕ :=
  let reached := run bound positive fuel tape
  match reached.sample with
  | none => (none,reached.steps+1)
  | some r =>
    let answer := query xs r.index reached.rest
    (answer.1.map (fun result => ((result.1,r.failed),(result.2,reached.used))),
      reached.steps+answer.2+8)

def draw (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    Option ((Bits × Bool) × EncodedSolverBits.Tape) × ℕ :=
  let len := count xs [] 0
  let fuel := count len.1 [] 0
  let picked := pick xs len.1 (by rw [show len.1 = _ from count_bound xs,encode_value]; exact positive)
    fuel.1 tape
  (picked.1,len.2+fuel.2+picked.2+3)

def Covers (p : Polynomial ℕ) : Prop := ∀ (xs : List Bits) (key source x : Bits),
  xs[value key]? = some x → (query xs key source).2 ≤ p.eval (size xs+key.length)

attribute [local irreducible] query in
theorem pick_spec {p : Polynomial ℕ} (cover : Covers p)
    (xs : List Bits) (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits)
    (len : value bound = xs.length) :
    (pick xs bound positive fuel tape).1 = (BinaryFamilyDraw.pick xs bound positive fuel tape).1 ∧
    (pick xs bound positive fuel tape).2 ≤
      (BinaryFamilyDraw.pick xs bound positive fuel tape).2 + p.eval (size xs+xs.length.size)+8 := by
  unfold pick BinaryFamilyDraw.pick
  dsimp only
  cases hit : (run bound positive fuel tape).sample with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some r =>
    have width := RejectionIndexWidth.index_length _ _ _ _ hit
    rw [len] at width
    have fits : value r.index < xs.length := r.index_lt.trans_eq len
    have within := List.getElem?_eq_getElem fits
    have eq := (StoredFamilyQuery.query_spec (run bound positive fuel tape).rest within).1
    have paid := (cover xs r.index (run bound positive fuel tape).rest _ within).trans
      (eval_mono p (Nat.add_le_add_left width (size xs)))
    simp only [eq,seek_value,within,Option.map_some]
    exact ⟨trivial,by omega⟩

theorem draw_spec {p : Polynomial ℕ} (cover : Covers p)
    (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).1 = (MeasuredDefaultFamilySampler.draw xs positive tape).1 ∧
    (draw xs positive tape).2 ≤
      5*(MeasuredDefaultFamilySampler.draw xs positive tape).2+p.eval (size xs+xs.length.size)+8 := by
  have len : value (count xs [] 0).1 = xs.length := by rw [count_bound,encode_value]
  have pos : 0 < value (count xs [] 0).1 := len.symm ▸ positive
  obtain ⟨eq,paid⟩ := pick_spec cover xs _ pos (count (count xs [] 0).1 [] 0).1 tape len
  rw [← BinaryFamilyDraw.draw_value]
  have cost := draw_relative xs positive tape
  simp only [draw,BinaryFamilyDraw.draw] at cost ⊢
  exact ⟨eq,by omega⟩

theorem draw_eq (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).1 = (MeasuredDefaultFamilySampler.draw xs positive tape).1 := by
  obtain ⟨_,cover⟩ := StoredFamilyPolynomial.polynomial
  exact (draw_spec cover xs positive tape).1

theorem draw_polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits) (positive : 0 < xs.length) (tape : Bits),
    (draw xs positive tape).2 ≤ p.eval (size xs) := by
  obtain ⟨p,cover⟩ := StoredFamilyPolynomial.polynomial
  refine ⟨5*(BinaryFamilySampler.budget X X+16*(X+1)^2+3)+p.comp (X+X)+8,?_⟩
  intro xs pos tape
  have n : xs.length ≤ size xs := Nat.le_add_right _ _
  have k := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=xs.length))).trans n
  have w : FairBitWords.width xs.length ≤ size xs := (BinaryBoundedSampler.size_eq_width pos).symm.le.trans k
  have earlier := MeasuredDefaultFamilySampler.draw_paid xs pos tape
  apply (draw_spec cover xs pos tape).2.trans
  simp only [eval_add,eval_mul,eval_ofNat,eval_pow,eval_one,eval_comp,eval_X]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (earlier.trans ?_))
    (eval_mono p (Nat.add_le_add_left k _))) 8
  unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
  simp only [eval_add,eval_mul,eval_ofNat,eval_pow,eval_one,eval_X]
  gcongr

end DirectedFlowCutGap.StoredFamilyDraw
