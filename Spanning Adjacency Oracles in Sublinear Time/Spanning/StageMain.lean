import Spanning.StagePoly

namespace Spanning.Stage
open Multi Color Scan GeneralRead Finset
variable {n : ℕ}

theorem worst_factor (hn : 2 ≤ n) :
    worst n ≤ n*base .three n*multiplier (Nat.clog 2 n) := by
  let L := Nat.clog 2 n
  let p := n*base .three n
  have a : n ≤ p := Nat.le_mul_of_pos_right _ (base_spec .three hn).1
  have pp : 1 ≤ p := (by omega : 1 ≤ n).trans a
  have h : setupFee n+9 ≤ 10*p+3*p+18*p+12*p+(L+1)*(12*p+22*p)+9*p := by
    have b := Nat.mul_le_mul_left (L+1) (Nat.add_le_add (Nat.mul_le_mul_left 12 a)
      (Nat.le_mul_of_pos_right 22 pp))
    unfold setupFee
    unfold L at *
    omega
  have u := Nat.mul_le_mul_left (L+1) (Nat.add_le_add (fee_factor hn)
    (Nat.le_mul_of_pos_right 14 pp))
  apply (Nat.add_le_add h u).trans_eq
  unfold multiplier p L
  ring

def Fast (I : Input n) (hn : 2 ≤ n) (m : Mode) (z : Seeds I m (base m n)) :=
  let q := loop I hn m (base m n) z
  q.steps ≤ n*base .three n*multiplier (Nat.clog 2 n) ∧
    ∃ H, Checks m I q.val H ∧ Spanner I.graph H m.stretch ∧
      H.card ≤ coefficient n * n * base m n

theorem fast (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    rare (n^92) (Fast I hn m) :=
  (roots I hn m).weaken (fun _ ok => ⟨ok.1.trans (worst_factor hn),ok.2⟩)

theorem theorem_1_5 (I : Input n) (hn : 2 ≤ n) :
    rare (n^92) (Fast I hn .three) := fast I hn .three

theorem theorem_1_6 (I : Input n) (hn : 2 ≤ n) :
    rare (n^92) (Fast I hn .five) := fast I hn .five

end Spanning.Stage
