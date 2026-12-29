import ShortcutComm.Layered
import ShortcutComm.Scale

/-! The exact path-system dependency used in Lemma 24. We only need
budgets P whose c-th root is at most the square of the (c+1)-st root
of n. The single long path covers the small-budget regime. -/

namespace ShortcutComm
open Paths
noncomputable section
variable {n d P : ℕ} {N S : ℝ}

theorem single_system (hn : 1 ≤ n) :
    ∃ Q : Family (Fin n), System Q ∧ Q.card = 1 ∧ total Q = n := by
  let p := List.finRange n
  let Q : Family (Fin n) := {p}
  have hr (u v : Fin n) (e : graph Q u v) : u < v := by
    obtain ⟨q,hq,as',bs,he⟩ := graph_iff.mp e
    have hq' := Finset.mem_singleton.mp hq
    have hs : p.Pairwise (· < ·) := List.pairwise_lt_finRange _
    rw [hq'] at he
    rw [he] at hs
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 v List.mem_cons_self
  have hg : DAG (graph Q) := by
    intro u v e w
    exact (not_le_of_gt (hr u v e)) (Grid.Layout.monotone id (fun a b h => (hr a b h).le) w)
  have ht : NoDetour Q := by
    intro q hq a _ b _ w
    have he : Q.erase q = ∅ := by rw [Finset.mem_singleton.mp hq]; simp [Q]
    rw [he] at w
    obtain ⟨_,w⟩ := w
    cases w with
    | nil => rfl
    | cons e =>
      obtain ⟨u,hu,_⟩ := graph_iff.mp e
      exact (Finset.notMem_empty u hu).elim
  refine ⟨Q,⟨hg,?_,?_,ht.free⟩,Finset.card_singleton _,by simp [total,Q,p]⟩
  · intro q hq; rw [Finset.mem_singleton.mp hq]; exact List.nodup_finRange _
  · intro q hq; rw [Finset.mem_singleton.mp hq]
    exact List.length_pos_iff.mp (by simpa [p] using (show 0 < n from hn))

namespace Grid

theorem budgets (hn : N^(d+2) = n) (hs : S^(d+1) = P)
    (h0 : 8 ≤ N) (h1 : N ≤ S) (h2 : S ≤ N^2) :
    ∃ Q : Family (Fin n), System Q ∧ Q.card ≤ P ∧
      N^2 * S^d ≤ 64^(d+1) * (total Q : ℝ) := by
  obtain ⟨L,r,hl,_,ha,hb,hc,hd⟩ := scales h0 h1 h2
  have hv : volume d L r ≤ n := by
    apply le_trans (box_bound hl d r)
    have := le_trans (pow_le_pow_left₀ (by positivity) ha (d+2)) hn.le
    exact_mod_cast this
  obtain ⟨g⟩ := layout hv
  refine ⟨g.paths,g.system,?_,?_⟩
  · rw [g.count hl]
    have := le_trans (pow_le_pow_left₀ (by positivity) hc (d+1)) hs.le
    exact_mod_cast this
  · rw [g.size hl]
    push_cast
    exact lower_size h0 h1 hb hd d

end Grid
open Grid

/-- Corollaries 41 and 42 of [9], in the range used in Appendix A,
combined with the single path. Here c = d + 1. -/
theorem bridgeSystems (hn : N^(d+2) = n) (hs : S^(d+1) = P)
    (h0 : 8 ≤ N) (hS : 0 ≤ S) (h2 : S ≤ N^2) (hP : 1 ≤ P) (hn' : 1 ≤ n) :
    ∃ Q : Family (Fin n), System Q ∧ Q.card ≤ P ∧
      kappa d * (n + N^2 * S^d) ≤ total Q := by
  have hf : 0 < factor d := lt_of_lt_of_le (by norm_num) (factor_ge d)
  by_cases h : N^2 * S^d ≤ n
  · obtain ⟨Q,hq,hc,ht⟩ := single_system hn'
    refine ⟨Q,hq,hc.symm ▸ hP,?_⟩
    rw [ht,kappa,inv_mul_le_iff₀ hf]
    have := mul_le_mul_of_nonneg_right (factor_ge d) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · have h1 : N ≤ S := by
      by_contra! h'
      apply h
      calc
        _ ≤ N^2 * N^d := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hS h'.le d) (sq_nonneg N)
        _ = n := by rw [←pow_add, Nat.add_comm 2 d,hn]
    obtain ⟨Q,hq,hc,ht⟩ := budgets hn hs h0 h1 h2
    refine ⟨Q,hq,hc,?_⟩
    rw [kappa,inv_mul_le_iff₀ hf,factor]
    linarith

end
end ShortcutComm
