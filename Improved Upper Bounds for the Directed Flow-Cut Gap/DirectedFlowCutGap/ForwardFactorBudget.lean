import DirectedFlowCutGap.ForwardFactorLoop

/-! The control overhead uses the number of attempted parameters
and the binary width of the bound, even after a complete refusal. -/
namespace DirectedFlowCutGap.ForwardFactorBudget

open BinaryArithmetic
open BinaryNaturalView (encode encode_paid decode decode_paid)
open ForwardFactorLoop (fee extra)

def perStep {R : Type*} [Semiring R] (x : R) :=
  4*(x+1)+32*(x+1)+32*(x+1+2)+16*(x+1)^2+7

def budget {R : Type*} [Semiring R] (w r : R) := 16*(w+1)^2+3+r*perStep w

theorem fee_le (n i : ℕ) (inside : i < n) : fee n (i+1) ≤ perStep n.size := by
  let left := (n-i).bits
  let prev := i.bits
  have hl : left.length ≤ n.size := by
    unfold left
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size (Nat.sub_le _ _)
  have hp : prev.length ≤ n.size+1 := by
    unfold prev
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size inside.le).trans (Nat.le_succ _)
  have width : (addCanonical prev [true]).1.length ≤ n.size := by
    rw [(canonical_values ..).2.2.1]
    unfold prev
    rw [value_bits]
    exact Nat.size_le_size inside
  have zero := (isZero_spec left).2
  have down := (predecessor_spec left).2.2
  have up := (canonical_charges hp (ys := [true]) (by simp)).1
  have index := (decode_paid (addCanonical prev [true]).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2))
  simp only [fee,Nat.add_sub_add_right,Nat.add_sub_cancel]
  change (isZero left).2+(predecessor left).2+(addCanonical prev [true]).2+
    (decode (addCanonical prev [true]).1).2+7 ≤ _
  unfold perStep
  omega

theorem extra_le {n r : ℕ} (inside : r ≤ n) : extra n r ≤ budget n.size r := by
  have bill : (∑ i ∈ Finset.range r, fee n (i+1)) ≤ r*perStep n.size := by
    have h := Finset.sum_le_sum (s:=Finset.range r)
      (fun i hi => fee_le n i ((Finset.mem_range.mp hi).trans_le inside))
    simpa using h
  exact Nat.add_le_add (Nat.add_le_add_right (encode_paid n) _) bill

theorem budget_mono {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) :
    budget a c ≤ budget b d := by
  unfold budget perStep
  gcongr

open Polynomial in
noncomputable def polynomial : Polynomial ℕ := budget X X

theorem eval (x : ℕ) : polynomial.eval x = budget x x := by
  simp only [polynomial,budget,perStep,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]

end DirectedFlowCutGap.ForwardFactorBudget
