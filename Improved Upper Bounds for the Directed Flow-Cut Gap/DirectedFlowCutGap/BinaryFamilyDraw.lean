import DirectedFlowCutGap.RejectionIndexWidth

/-! The only traversal of the data list is a binary count followed, on a
successful or default draw, by a binary seek. No lookup table is materialized. -/
namespace DirectedFlowCutGap.BinaryFamilyDraw
open BinaryArithmetic BinaryFamilyAccess
open BinaryRejectionAttempt (run)
open BinaryNaturalView (encode encode_bits encode_value)
variable {α : Type}

def pick (xs : List α) (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    Option ((α × Bool) × EncodedSolverBits.Tape) × ℕ :=
  let reached := run bound positive fuel tape
  match reached.sample with
  | none => (none,reached.steps+1)
  | some r =>
    let x := seek xs r.index 0
    (x.1.map (fun item => ((item,r.failed),(reached.rest,reached.used))),reached.steps+x.2+3)

theorem pick_value (xs : List α) (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits)
    (len : value bound = xs.length) :
    (pick xs bound positive fuel tape).1 =
      let reached := run bound positive fuel tape
      reached.sample.map fun r =>
        ((xs.get (Fin.cast len (BinaryBoundedSampler.observe r).value),r.failed),
          (reached.rest,reached.used)) := by
  unfold pick
  dsimp only
  cases hit : (run bound positive fuel tape).sample with
  | none => rfl
  | some r =>
    have fits : value r.index < xs.length := r.index_lt.trans_eq len
    simp only [seek_value,List.getElem?_eq_getElem fits,Option.map_some]
    rfl

theorem pick_paid (xs : List α) (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits)
    (len : value bound = xs.length) :
    (pick xs bound positive fuel tape).2 ≤
      (run bound positive fuel tape).steps + xs.length*(36*(xs.length.size+1)+4)+3 := by
  unfold pick
  dsimp only
  cases hit : (run bound positive fuel tape).sample with
  | none => dsimp; omega
  | some r =>
    have width := RejectionIndexWidth.index_length _ _ _ _ hit
    rw [len] at width
    have h := seek_paid xs r.index 0 width
    have fits : value r.index + 1 ≤ xs.length := r.index_lt.trans_eq len
    exact Nat.add_le_add_right (Nat.add_le_add_left (h.trans (by rw [Nat.zero_add]
                                                                 exact Nat.mul_le_mul_right _ fits)) _) _

theorem count_bound (xs : List α) :
    (count xs [] 0).1 = (encode xs.length).1 := by
  rw [count_value,encode_bits,show value [] = 0 by rfl,Nat.zero_add]

theorem count_size (xs : List α) : (count xs [] 0).1.length = xs.length.size := by
  rw [count_bound,encode_bits,Nat.size_eq_bits_len]

theorem count_fuel (xs : List α) (positive : 0 < xs.length) :
    (count (count xs [] 0).1 [] 0).1 = (encode (FairBitWords.width xs.length)).1 := by
  rw [count_bound (count xs [] 0).1,count_size,BinaryBoundedSampler.size_eq_width positive]

def draw (xs : List α) (positive : 0 < xs.length) (tape : Bits) :
    Option ((α × Bool) × EncodedSolverBits.Tape) × ℕ :=
  let len := count xs [] 0
  let fuel := count len.1 [] 0
  let picked := pick xs len.1 (by rw [show len.1 = _ from count_bound xs,encode_value]; exact positive)
    fuel.1 tape
  (picked.1,len.2+fuel.2+picked.2+3)

theorem draw_formula (xs : List α) (positive : 0 < xs.length) (tape : Bits) :
    let picked := pick xs (encode xs.length).1 ((encode_value xs.length).symm ▸ positive)
      (encode (FairBitWords.width xs.length)).1 tape
    draw xs positive tape =
      (picked.1,(count xs [] 0).2+(count (count xs [] 0).1 [] 0).2+picked.2+3) := by
  simp only [draw,count_fuel xs positive]
  simp only [count_bound]

theorem draw_value (xs : List α) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).1 = (MeasuredDefaultFamilySampler.draw xs positive tape).1 := by
  rw [draw_formula]
  dsimp only
  rw [pick_value _ _ _ _ _ (encode_value xs.length)]
  rfl

def traversal (length : ℕ) : ℕ := (length+1)*(68*(length.size+1)+12)+6

theorem draw_paid (xs : List α) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).2 ≤
      (run (encode xs.length).1 ((encode_value xs.length).symm ▸ positive)
        (encode (FairBitWords.width xs.length)).1 tape).steps + traversal xs.length := by
  have short : (count xs [] 0).1.length ≤ xs.length := by
    rw [count_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have c := count_paid (cap := xs.length) xs [] 0 (by simp [value]) (Nat.zero_le _)
  have t := count_paid (cap := xs.length) (count xs [] 0).1 [] 0
    (by simpa only [value,Nat.zero_add] using short) (Nat.zero_le _)
  have s := t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right short 1)) 0)
  have p := pick_paid xs _ ((encode_value xs.length).symm ▸ positive)
    (encode (FairBitWords.width xs.length)).1 tape (encode_value xs.length)
  rw [draw_formula]
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c s) p) 3).trans ?_
  unfold traversal
  nlinarith

theorem draw_relative (xs : List α) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).2 ≤ 5*(MeasuredDefaultFamilySampler.draw xs positive tape).2 := by
  have short : xs.length.size ≤ xs.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : traversal xs.length ≤ 5 * BinaryFamilySampler.listCharge xs.length + 6 := by
    unfold traversal BinaryFamilySampler.listCharge
    have m := Nat.mul_le_mul_left (xs.length+1) (show
      68*(xs.length.size+1)+12 ≤ 80*(xs.length+1) by omega)
    nlinarith
  refine (draw_paid xs positive tape).trans ?_
  let steps := (run (encode xs.length).1 ((encode_value xs.length).symm ▸ positive)
    (encode (FairBitWords.width xs.length)).1 tape).steps
  change steps + traversal xs.length ≤ 5*((encode xs.length).2 +
    (encode (FairBitWords.width xs.length)).2 + steps + 8 +
    BinaryFamilySampler.listCharge xs.length + 3)
  omega

end DirectedFlowCutGap.BinaryFamilyDraw
