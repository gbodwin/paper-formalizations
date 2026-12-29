import Spanning.JointSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Spanning.Lower
open Finset
variable {n p C k r : ℕ}

/-- Double count over whole random seeds, label permutations and the
bridge cell. No averaging over the answers to separate queries. -/
theorem strong_count (F : Frame n r) (s : Scheme n p 0)
    (good : ∀ I : Input n, s.coins.card ≤ C*(wins s I k true).card) :
    r*r ≤ C*(6*p*r+(k+r)) := by
  classical
  let X := Labels n
  let Y := Cell r
  let b := 6*p*r+(k+r)
  let a (σ : X) (z : Y) (w : s.Seed) : ℕ :=
    if Correct (F.test σ z) (s.program w) k true then 1 else 0
  have row (σ : X) (z : Y) : s.coins.card ≤ C*∑ w ∈ s.coins, a σ z w := by
    have g := good (F.test σ z)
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

theorem linear_arithmetic (large : 32*C+8 ≤ n) (small : 128*C*k ≤ n^2)
    (count : (n/4)*(n/4) ≤ C*(6*p*(n/4)+(k+n/4))) : n ≤ 192*C*p := by
  let r := n/4
  have rp : 0 < r := by unfold r; omega
  have size : 2*C*k ≤ r*r := by
    have h : n ≤ 8*r := by unfold r; omega
    nlinarith [Nat.mul_le_mul h h]
  have h : r ≤ 12*C*p+2*C := by
    apply Nat.le_of_mul_le_mul_right _ rp
    change r*r ≤ C*(6*p*r+(k+r)) at count
    nlinarith
  have a : n ≤ 8*r := by unfold r; omega
  linarith

/-- Theorem 3.2 with exactly the quantifiers of the strong-model target. -/
theorem theorem_3_2 (p size : ℕ → ℕ) (h : StrongFamily p size)
    (small : Subquadratic size) : ∃ K N : ℕ, ∀ n ≥ N, n ≤ K*p n := by
  obtain ⟨C,N,_,g⟩ := h
  obtain ⟨M,t⟩ := small (128*C)
  refine ⟨192*C,N+M+32*C+8,fun n hn => ?_⟩
  obtain ⟨s,w⟩ := g n (by omega)
  exact linear_arithmetic (by omega) (t n (by omega))
    (strong_count (Frame.make (show 4*(n/4) ≤ n by omega)) s w)

end Spanning.Lower
