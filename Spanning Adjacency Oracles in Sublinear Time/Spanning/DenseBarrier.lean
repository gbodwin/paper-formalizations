import Spanning.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Spanning.Lower
open Finset
variable {n p C k r : ℕ}

/-- Double count over whole random seeds, label permutations and the
bridge cell. No averaging over the answers to separate queries. -/
theorem frame_count (F : Frame n r) (s : Scheme n p 0)
    (good : ∀ σ : Labels n, ∀ z : Cell r, s.coins.card ≤ C*(wins s (F.test σ z) k true).card) :
    r*r ≤ C*(6*p*r+(k+r)) := by
  classical
  let X := Labels n
  let Y := Cell r
  let b := 6*p*r+(k+r)
  let a (σ : X) (z : Y) (w : s.Seed) : ℕ :=
    if Correct (F.test σ z) (s.program w) k true then 1 else 0
  have row (σ : X) (z : Y) : s.coins.card ≤ C*∑ w ∈ s.coins, a σ z w := by
    have g := good σ z
    rw [wins,filter_sum] at g
    exact g
  have col (w : s.Seed) :
      ∑ σ : X, ∑ z : Y, a σ z w ≤ Fintype.card X * b := by
    have g := F.joint (s.program w) k
    simp only [Frame.correctCells,filter_sum] at g
    exact g
  have exch (σ : X) : (∑ z : Y, ∑ w ∈ s.coins, a σ z w) =
      ∑ w ∈ s.coins, ∑ z : Y, a σ z w := sum_comm
  have eq : Fintype.card Y = r*r := by simp [Y,Cell]
  have live : 0 < Fintype.card X*s.coins.card :=
    Nat.mul_pos Fintype.card_pos (card_pos.mpr s.live)
  apply Nat.le_of_mul_le_mul_left _ live
  calc
    _ = ∑ _ : X, ∑ _ : Y, s.coins.card := by
      simp only [sum_const,card_univ,eq,nsmul_eq_mul,Nat.cast_id]
      ring
    _ ≤ ∑ σ : X, ∑ z : Y, C*∑ w ∈ s.coins, a σ z w :=
      sum_le_sum fun σ _ => sum_le_sum fun z _ => row σ z
    _ = C*∑ w ∈ s.coins, ∑ σ : X, ∑ z : Y, a σ z w := by
      simp_rw [← mul_sum,exch]
      rw [sum_comm]
    _ ≤ C*∑ _ ∈ s.coins, Fintype.card X*b :=
      Nat.mul_le_mul_left C (sum_le_sum fun w _ => col w)
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,b]
      ring


theorem dense_linear (s : Scheme n p 0) (big : 32*C+16 ≤ n) (small : 128*C*k ≤ n^2)
    (good : ∀ I : Input n, DenseBand I → s.coins.card ≤ C*(wins s I k true).card) :
    n ≤ 192*C*p := by
  let F := Frame.make (show 4*(n/4) ≤ n by omega)
  exact linear_arithmetic (by omega) small (frame_count F s fun σ z =>
    good _ (F.dense (by omega) σ z))

/-- Specialize to n=t², D=n, C_reg=8 and r=1/t. Even retaining just
connectivity, no promised-edge scheme with these two simultaneous
polylogarithmic allowances succeeds on all dense inputs. -/
theorem no_subunit_five (A C d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ p k : ℕ, ∀ s : Scheme (t^2) p 0,
      p ≤ A*t*(1+Nat.clog 2 (t^2))^d →
      k ≤ A*(t^2+t^3)*(1+Nat.clog 2 (t^2))^d →
      ¬ ∀ I : Input (t^2), DenseBand I → s.coins.card ≤ C*(wins s I k true).card := by
  obtain ⟨N,g⟩ := Exposure.eventual_polylog ((512*C*A)^2) (d*2)
  refine ⟨N+32*C+16,fun t ht p k s hp hk good => ?_⟩
  let L := (1+Nat.clog 2 (t^2))^d
  have tp : 1 ≤ t := by omega
  have tsq : t ≤ t^2 := by nlinarith
  have h : (512*C*A*L)^2 ≤ t^2 := by
    unfold L
    rw [mul_pow,← pow_mul]
    exact g _ (by omega)
  have l : 512*C*A*L ≤ t := by nlinarith
  have small : 128*C*k ≤ (t^2)^2 := by
    calc
      _ ≤ 128*C*(A*(t^2+t^3)*L) := Nat.mul_le_mul_left _ hk
      _ ≤ 512*C*A*L*t^3 := by
        have a : t^2 ≤ t^3 := by rw [pow_succ t 2];simpa using Nat.mul_le_mul_left (t^2) tp
        linarith [Nat.mul_le_mul_left (128*C*A*L) a,Nat.zero_le (C*A*L*t^3)]
      _ ≤ t*t^3 := Nat.mul_le_mul_right _ l
      _ = _ := by ring
  have u := dense_linear s (by omega) small good
  have v : 2*(192*C*p) ≤ t^2 := by
    calc
      _ ≤ 2*(192*C*(A*t*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
      _ ≤ 512*C*A*L*t := by linarith [Nat.zero_le (C*A*L*t)]
      _ ≤ t^2 := by rw [sq];exact Nat.mul_le_mul_right _ l
  omega

end Spanning.Lower
