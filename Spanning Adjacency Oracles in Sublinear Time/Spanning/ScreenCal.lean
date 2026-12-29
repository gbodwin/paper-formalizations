import Spanning.ScreenGrid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

namespace Spanning.Screen
open Scan
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {T D r : K}

noncomputable def batch (n : ℕ) (T : K) := ⌈4*n/T⌉₊

theorem calibration (hn : 2 ≤ n) (tp : 0 < T) (tn : T ≤ n) :
    0 < batch n T ∧ 4*n ≤ (batch n T:K)*T ∧ (batch n T:K)*T ≤ 5*n := by
  have np : (0:K) < n := Nat.cast_pos.mpr (by omega)
  have p : 0 < 4*n/T := div_pos (mul_pos (by norm_num) np) tp
  refine ⟨Nat.ceil_pos.mpr p,(div_le_iff₀ tp).mp (Nat.le_ceil _),?_⟩
  have a := (lt_div_iff₀ tp).mp (show (batch n T:K)-1 < 4*n/T from
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one p.le))
  linarith

theorem big_count (I : Input n) (hn : 2 ≤ n) (tp : 0 < T) (tn : T ≤ n)
    (avg : (volume I.graph:K) = n*D) (h : T ≤ D) :
    Fintype.card (Pair n) ≤ batch n T * (hits I).card := by
  have c := (calibration hn tp tn).2.1
  apply (pair_count hn).2.trans
  rw [hit_volume]
  apply (Nat.cast_le (α := K)).mp
  push_cast
  rw [avg]
  have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (batch n T))
  have u := mul_le_mul_of_nonneg_left (c.trans a) (Nat.cast_nonneg n)
  linarith only [u]

theorem small_count (I : Input n) (hn : 2 ≤ n) (tp : 0 < T) (tn : T ≤ n)
    (avg : (volume I.graph:K) = n*D) (h : 1024*D ≤ T) :
    16*(batch n T*4)*(hits I).card ≤ Fintype.card (Pair n) := by
  have c := (calibration hn tp tn).2.2
  apply le_trans _ (pair_count hn).1
  rw [hit_volume]
  apply (Nat.cast_le (α := K)).mp
  push_cast
  rw [avg]
  have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (batch n T))
  have u := mul_le_mul_of_nonneg_left (a.trans c) (Nat.cast_nonneg n)
  linarith only [u,sq_nonneg (n:K)]

end Spanning.Screen
