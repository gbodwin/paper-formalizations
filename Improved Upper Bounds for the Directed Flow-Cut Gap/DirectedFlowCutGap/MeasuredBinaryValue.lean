import DirectedFlowCutGap.BinaryArithmetic

/-! Decode a little-endian literal integer. Charge one-bit shifts and
increments at a width bounded by the inspected suffix. -/
namespace DirectedFlowCutGap.MeasuredBinaryValue

open BinaryArithmetic

def read : Bits → Nat × Nat
  | [] => (0,1)
  | bit::rest =>
    let suffix := read rest
    (bit.toNat+2*suffix.1,suffix.2+2*(rest.length+1)+4)

theorem read_value (word : Bits) : (read word).1 = value word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [read,value,ih]

def budget {R : Type*} [Semiring R] (width : R) : R := (width+1)*(2*width+6)

theorem read_work (word : Bits) : (read word).2 ≤ budget word.length := by
  induction word with
  | nil => decide
  | cons bit rest ih =>
    have previous := ih.trans (Nat.mul_le_mul_left (rest.length+1)
      (show 2*rest.length+6 ≤ 2*(rest.length+1)+6 by omega))
    have one : 2*(rest.length+1)+4 ≤ 2*(rest.length+1)+6 := by omega
    change (read rest).2+2*(rest.length+1)+4 ≤
      (rest.length+1+1)*(2*(rest.length+1)+6)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem budget_mono {a b : Nat} (h : a ≤ b) : budget a ≤ budget b := by
  unfold budget
  gcongr

theorem budget_eval (width : Polynomial Nat) (x : Nat) :
    (budget width).eval x = budget (width.eval x) := by
  simp [budget]

end DirectedFlowCutGap.MeasuredBinaryValue
