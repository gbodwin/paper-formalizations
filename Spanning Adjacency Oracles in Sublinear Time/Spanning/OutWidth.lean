import Spanning.OutTotal
import Spanning.FairChance

namespace Spanning.Out
open Finset Sampling.Machine
variable {n c C : ℕ} {ε : ℝ}

theorem request_width (ep : 0 < ε) (c C n : ℕ) :
    request n c C (resolution ε n) ≤ c*Nat.clog 2 n+2*C*(n+1) := by
  have a := counter_limit ep n 1
  simp only [State.factor,Nat.cast_one,one_mul] at a
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _

theorem full_request (cp : 0 < C) (ep : 0 < ε) (h : ε ≤ 1/((n:ℝ)+1)) (c : ℕ) :
    n+1 ≤ request n c C ε := by
  have low : n+1 ≤ ⌈1/ε⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ ep,Nat.cast_add,Nat.cast_one,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp h
  exact low.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*C)).trans
    (Nat.le_add_left _ (c*Nat.clog 2 n)))

theorem same_amount (cp : 0 < C) (ep : 0 < ε) (n c s : ℕ) (h : s ≤ n) :
    min (request n c C (resolution ε n)) s = min (request n c C ε) s := by
  rcases le_total (1/((n:ℝ)+1)) ε with a|a
  · rw [resolution,max_eq_left a]
  · have b := full_request cp ep a c
    have j := full_request cp (by positivity : (0:ℝ) < 1/((n:ℝ)+1)) le_rfl c
    rw [resolution,max_eq_right a,min_eq_right (by omega : s ≤ request n c C (1/((n:ℝ)+1))),
        min_eq_right (by omega : s ≤ request n c C ε)]

theorem same_pool (I : Input n) (cp : 0 < C) (ep : 0 < ε) (c : ℕ) :
    pool I.graph (request n c C (resolution ε n)) = pool I.graph (request n c C ε) := by
  unfold pool
  apply congrArg Fintype.piFinset
  funext v
  have bound : (nb I.graph v).card ≤ n := by
    simpa only [Vertex,Fintype.card_fin] using card_le_univ (nb I.graph v)
  rw [draw,draw,same_amount cp ep n c _ bound]

end Spanning.Out
