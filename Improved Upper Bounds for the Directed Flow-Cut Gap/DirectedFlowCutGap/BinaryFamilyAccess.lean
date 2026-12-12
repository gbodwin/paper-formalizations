import DirectedFlowCutGap.JointShortDraw
import DirectedFlowCutGap.ForwardFactorDraw

/-! Traverse a family using binary words. Both loops are tail recursive.
The bounds charge list-cell traversal and the actual Boolean operations
for zero tests, increments, trimming and predecessors. -/
namespace DirectedFlowCutGap.BinaryFamilyAccess

open BinaryArithmetic
variable {α : Type}

def count : List α → Bits → ℕ → Bits × ℕ
  | [],word,fee =>
    let last := trim word
    (last.1,fee+last.2+1)
  | _::xs,word,fee =>
    let step := increment true word
    let clean := trim step.1
    count xs clean.1 (fee+step.2+clean.2+3)

theorem count_value (xs : List α) (word : Bits) (fee : ℕ) :
    (count xs word fee).1 = (value word + xs.length).bits := by
  induction xs generalizing word fee with
  | nil =>
    have eq := normal_bits (trim_spec word).1
    rw [(trim_spec word).2.1] at eq
    simpa only [count,List.length_nil,Nat.add_zero] using eq.symm
  | cons x xs ih =>
    rw [count,ih,(trim_spec _).2.1,(increment_spec _ _).1,Bool.toNat_true,List.length_cons]
    congr 1
    omega

theorem count_paid {cap : ℕ} (xs : List α) (word : Bits) (fee : ℕ)
    (fits : value word + xs.length ≤ cap) (width : word.length ≤ cap.size) :
    (count xs word fee).2 ≤ fee + (xs.length+1)*(16*(cap.size+1)+4) := by
  induction xs generalizing word fee with
  | nil =>
    simp only [count,List.length_nil,Nat.zero_add,Nat.one_mul,(trim_spec _).2.2.2]
    omega
  | cons x xs ih =>
    have inc := increment_spec true word
    let next := (increment true word).1
    have ok : value next + xs.length ≤ cap := by
      rw [show value next = _ from inc.1,Bool.toNat_true]
      rw [List.length_cons] at fits
      omega
    have step := ih (trim next).1 (fee+(increment true word).2+(trim next).2+3)
      (by rw [(trim_spec _).2.1]; exact ok)
      (by rw [trim_length]; exact Nat.size_le_size (by omega))
    rw [count,List.length_cons,Nat.succ_mul]
    refine step.trans ?_
    have charge := (trim_spec next).2.2.2
    have short : next.length ≤ word.length+1 := inc.2.1
    omega

def seek : List α → Bits → ℕ → Option α × ℕ
  | [],_,fee => (none,fee+1)
  | x::xs,index,fee =>
    let test := isZero index
    if test.1 then (some x,fee+test.2+3) else
      let step := predecessor index
      seek xs step.1 (fee+test.2+step.2+4)

theorem seek_value (xs : List α) (index : Bits) (fee : ℕ) :
    (seek xs index fee).1 = xs[value index]? := by
  induction xs generalizing index fee with
  | nil => simp [seek]
  | cons x xs ih =>
    rw [seek]
    dsimp only
    simp only [(isZero_spec index).1]
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [ih,(predecessor_spec _).1]
      cases eq : value index with
      | zero => contradiction
      | succ i => simp

theorem seek_paid {cap : ℕ} (xs : List α) (index : Bits) (fee : ℕ)
    (width : index.length ≤ cap) :
    (seek xs index fee).2 ≤ fee + (value index+1)*(36*(cap+1)+4) := by
  induction xs generalizing index fee with
  | nil =>
    rw [seek,Nat.succ_mul]
    dsimp
    omega
  | cons x xs ih =>
    have test := isZero_spec index
    rw [seek]
    dsimp only
    split
    · rw [Nat.succ_mul]
      dsimp
      omega
    · rename_i running
      have pos : 0 < value index := Nat.pos_of_ne_zero fun e => running (test.1.mpr e)
      have pred := predecessor_spec index
      have size : (predecessor index).1.length ≤ cap := by
        rw [pred.2.1]
        exact (Nat.size_le_size (Nat.sub_le ..)).trans ((trim_length index).symm.le.trans
          ((trim_spec index).2.2.1.trans width))
      refine (ih _ _ size).trans ?_
      rw [pred.1,Nat.sub_add_cancel pos,Nat.succ_mul (value index) (36*(cap+1)+4)]
      omega

end DirectedFlowCutGap.BinaryFamilyAccess
