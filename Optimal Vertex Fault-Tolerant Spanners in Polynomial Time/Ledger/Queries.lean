import Ledger.Applications
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Lemma 3.4's finer accounting, using one logarithmic charge per edge
for sorting and (n + current edges)(1+L) for sampling and SSSP per draw. -/
def scans (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V) :=
  G.edgeFinset.card*depth V + ∑ e ∈ G.edgeFinset,
    (48*depth V)*((Fintype.card V + (before T e (greedyInput G w)).card)*(1+depth V))

theorem scan_bound (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V)
    {f k C U : ℕ} (hf : 1 ≤ f) (hk : 1 ≤ k) (hn : f ≤ Fintype.card V)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k)
    (h : Result G (output G w T) w k f C) :
    scans G w T ≤ (1+96*(1+C))*G.edgeFinset.card*U*(depth V)^2 := by
  have ht := units hk h hu
  rw [label_eq] at ht
  have hn' : Fintype.card V ≤ U :=
    (Nat.le_mul_of_pos_left _ hf).trans ((Nat.pow_le_pow_iff_left
      (by omega : k ≠ 0)).mp ((scale hn hk).trans hu))
  have hl : 1 ≤ depth V := by unfold depth;omega
  have hb : G.edgeFinset.card*depth V ≤ G.edgeFinset.card*U*(depth V)^2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  unfold scans
  refine le_trans (Nat.add_le_add hb (sum_le_sum
    (g:=fun _ => 96*(1+C)*U*(depth V)^2) ?_)) ?_
  · intro e he
    have hh := (card_le_card (greedy_step G w T (mem_edgeFinset.mp he)).1).trans ht
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add hn' hh)
      (by omega : 1+depth V ≤ 2*depth V))).trans_eq ?_
    ring
  · rw [sum_const,smul_eq_mul]
    exact le_of_eq (by ring)
end PolynomialVFT.Ledger
