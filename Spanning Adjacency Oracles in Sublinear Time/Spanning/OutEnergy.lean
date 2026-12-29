import Spanning.Migration
import Spanning.OutGreedy
import Spanning.PairGrow

namespace Spanning.Out
open Finset Sampling State
variable {n : ℕ} {s t : State (Vertex n)} {e : Edge n} {G : Graph (Vertex n)} {b : ℕ}

def energy (s : State (Vertex n)) := ∑ x, Nat.log 2 (s.mass x)

theorem energy_limit (s : State (Vertex n)) : energy s ≤ n*Nat.clog 2 n := by
  have a (x : Vertex n) : Nat.log 2 (s.mass x) ≤ Nat.clog 2 n := by
    apply le_trans _ (Nat.log_le_clog _ _)
    apply Nat.log_mono_right
    simpa [Vertex,mass] using card_le_univ (s.block x)
  simpa [energy,Vertex] using sum_le_sum (s := univ) fun x _ => a x

theorem energy_step (h : e ∈ successes G s b) :
    energy s + (leaving s b e).card ≤ energy (s.merge e) := by
  obtain ⟨_,ne,lo,_⟩ := mem_filter.mp h
  have big : 2^(b+1) ≤ (s.merge e).mass e.1 := by
    apply le_trans _ (State.combined ne)
    unfold smaller at lo
    rw [pow_succ]
    omega
  have cost : (leaving s b e).card = ∑ x, if x ∈ leaving s b e then 1 else 0 := by
    simp
  unfold energy
  rw [cost,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · rename_i m
    obtain ⟨a,r⟩ := (leaving_iff _).mp m
    have small := Nat.log_lt_of_lt_pow (s.mass_pos x).ne' a.2
    have eq := mass_eq ((merged_members s e x).mpr r)
    rw [eq]
    exact (show Nat.log 2 (s.mass x)+1 ≤ b+1 by omega).trans
      (Nat.le_log_of_pow_le (by decide) big)
  · rw [add_zero]
    exact Nat.log_mono_right (s.growth e x)

theorem scale_ok (hne : s.label e.1 ≠ s.label e.2) :
    e ∈ successes {e} s (Nat.log 2 (s.smaller e)) := by
  have p : 0 < s.smaller e := lt_min (s.mass_pos _) (s.mass_pos _)
  exact mem_filter.mpr ⟨mem_singleton_self _,hne,Nat.pow_log_le_self 2 p.ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩

end Spanning.Out
