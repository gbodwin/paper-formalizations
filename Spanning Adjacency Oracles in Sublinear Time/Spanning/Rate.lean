import Spanning.Duration

namespace Spanning.Sampling.Machine
open Finset State Lottery
variable {n : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

theorem timed_scale (n L D : ℕ) (large : n ≤ 2^L) :
    err D (8*(D+L*99)) * ((n^97 : ℕ) : ℚ) ≤ 1 := by
  apply le_trans _ (err_cap D (L*99))
  apply mul_le_mul_of_nonneg_left _ (err_pos _ _)
  have h : n^97 ≤ 2^(L*99) := by
    rw [pow_mul]
    have r : 1 ≤ 2^L := Nat.two_pow_pos _
    exact (Nat.pow_le_pow_left large 97).trans (Nat.pow_le_pow_right r (by decide))
  exact_mod_cast h

theorem initial_draws (n L R j : ℕ) :
    credits L (initial : RunState (Vertex n)) * (3*R*j) ≤ drawsBound n L R j := by
  unfold drawsBound
  apply Nat.mul_le_mul_right
  have card : Fintype.card (Vertex n) = n := Fintype.card_fin _
  simp only [credits,initial,Nat.sub_zero,card]
  have h : ((start (V := Vertex n)).low 0).card ≤ n := by
    simpa [Vertex] using card_le_univ ((start (V := Vertex n)).low 0)
  exact (Nat.add_le_add_left h _).trans (le_of_eq (by ring))

open Classical in
/-- The simultaneous event for the bounded implementation. Starting at
the actual group weights, every trial uses one unit of global fuel.
Early exhaustion is included in failure. -/
theorem timed_guarantee (I : Input n) (o : Order n) (hn : 2 ≤ n)
    {ε : K} (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor ε L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    timed I o L R j (Nat.le_pow_clog (by decide) n) (fun x => ¬goodOutput I ε D U x)
      (n+L) initial (init I o) (initial_ok I o) 0 (2*n)
      (8*(D+j)) * ((n^97 : ℕ) : ℚ) ≤ 2 := by
  intro L R j D U
  have card : Fintype.card (Vertex n) = n := Fintype.card_fin _
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) n
  have short : 2^(L-1) ≤ Fintype.card (Vertex n) := by
    rw [card]
    exact (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn).le
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have rp : 0 < R := (rounded ep es lp (V := Vertex n) (by rw [card]; exact large)).rpos
  have jp : 0 < j := Nat.mul_pos lp (by decide)
  let P := fun x => ¬goodOutput I ε D U x
  have h := time_compare (I := I) (z := initial) o large short rp jp P (n+L)
    (initial_ok I o) 0 (2*n) (8*(D+j))
  apply le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [add_mul]
  have tail := mul_le_mul_of_nonneg_right
    (err_mono (initial_draws n L R j) (8*(D+j))) (Nat.cast_nonneg (α := ℚ) (n^97))
  exact (add_le_add (uniform_machine I o hn ep es)
    (tail.trans (timed_scale n L D large))).trans (by norm_num)

end Spanning.Sampling.Machine
