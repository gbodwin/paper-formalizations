import Spanning.RowCost
import Spanning.IntegerMachine

namespace Spanning.Random
open Sampling Sampling.Machine State
variable {n : ℕ} {I : Input n} {M : Machine n} {z : RunState (Vertex n)}

theorem execute_cost (o : Order n) (L R j : ℕ) (large : n ≤ 2^L)
    (fuel : ℕ) (v : Machine.Valid M I z.cur z.b)
    (H : RAM.Heap) (d u t : ℕ) :
    Program.budget (L+L) (execute I o L R j fuel z.b M H d u t) (5*t+1) := by
  induction fuel generalizing z M H d u t with
  | zero => trivial
  | succ k ih =>
    rw [execute]
    by_cases lt : z.b < L
    · rw [ite_eq_left lt]
      split
      · apply batch_budget v large
        intro w hw t'
        have valid : ∀ i, w i ∈ I.graph :=
          fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        rw [scanTape_eq M z.b w valid,← take_level z]
        exact ih (v.next_ok o lt w) _ _ _ t'
      · exact ih (z := advance z) (v.rebuild o) H d (u+2*n) t
    · rw [ite_eq_right lt]
      trivial

theorem depth_power (hn : 2 ≤ n) {R : ℕ} (rp : 0 < R)
    (lim : R ≤ Nat.clog 2 n*(n+1)) :
    let L := Nat.clog 2 n
    5*verticesTried n L R+1 ≤ n^23 := by
  intro L
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have f : R ≤ n*(2*n) := lim.trans (Nat.mul_le_mul hl (by omega))
  have t := (tried_le (show 1 ≤ n by omega) lp rp).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) f)
  have q : 79201 ≤ n^18 := le_trans (by decide : 79201 ≤ 2^18) (Nat.pow_le_pow_left hn _)
  calc
    _ ≤ 5*(7920*n*n^2*(n*(2*n)))+n^5 := Nat.add_le_add (Nat.mul_le_mul_left _ t)
      (Nat.pow_pos (by omega))
    _ = 79201*n^5 := by ring
    _ ≤ n^18*n^5 := Nat.mul_le_mul_right _ q
    _ = _ := by rw [← pow_add]

theorem bit_slack (hn : 2 ≤ n) {D : ℕ} (h : D ≤ n^23) :
    ((D:ℚ)/2^(128*Nat.clog 2 n)) * ((n^96:ℕ) : ℚ) ≤ 1 := by
  let L := Nat.clog 2 n
  have a : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have b : D*n^96 ≤ 2^(128*L) := by
    calc
      _ ≤ n^23*n^96 := Nat.mul_le_mul_right _ h
      _ = n^119 := by rw [← pow_add]
      _ ≤ n^128 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ (2^L)^128 := Nat.pow_le_pow_left a _
      _ = _ := by rw [← pow_mul,Nat.mul_comm]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast b

end Spanning.Random
