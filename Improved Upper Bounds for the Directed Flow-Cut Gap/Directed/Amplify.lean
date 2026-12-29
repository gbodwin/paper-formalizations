import Directed.AdaptiveBound
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {G : V → V → Prop} [DecidableRel G] {L ρ : ℝ} {p : Law (Finset V)} {m D : ℕ}

theorem Law.prob_mono {X : Type} (q : Law X) {A B : X → Prop} (h : ∀ x, A x → B x) :
    q.prob A ≤ q.prob B := by
  apply q.mono
  intro i
  split_ifs with a b
  · exact le_rfl
  · exact (b (h _ a)).elim
  · exact zero_le_one
  · exact le_rfl

theorem algorithm_two (hl : 1 ≤ L) (hlN : L ≤ Fintype.card V)
    (hD : Fintype.card V ≤ 2^D) (hp : 0 < ρ)
    (hρ : (Fintype.card V:ℝ)^3 < ρ^m) (run : Original G L ρ p) (C : ℕ) :
    (∀ i, Program.Transversal G L (univ \ p.out i)) ∧
    (p.runs (D*C)).prob (fun us => ∀ u ∈ us,
      ((Fintype.card V:ℝ)/L)^3 * (overhead m D ρ)^2 < ((univ \ u).card:ℝ)^2)
        ≤ 1/(Fintype.card V:ℝ)^C := by
  refine ⟨correct (zero_lt_one.trans_le hl) run,?_⟩
  let A := fun u : Finset V =>
    ((Fintype.card V:ℝ)/L)^3 * (overhead m D ρ)^2 < ((univ \ u).card:ℝ)^2
  have hn : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by norm_num) (hl.trans hlN)
  have hy : 0 ≤ p.mean bill := (p.const 0).symm.le.trans (p.mono fun _ => bill_nn _)
  have h : p.prob A ≤ 1/2 := by
    refine le_trans (p.prob_mono ?_) (p.markov bill bill_nn (B:=p.mean bill+1) (by positivity) (by linarith))
    intro u bad
    have e := (original_bound hl hlN hD hp hρ run).trans_lt bad
    rw [← bill_eq] at e
    exact lt_of_not_ge fun ge => e.not_ge (pow_le_pow_left₀ (bill_nn u) ge _)
  rw [Law.repeat_prob]
  have hn' : (Fintype.card V:ℝ) ≤ 2^D := by exact_mod_cast hD
  calc
    _ ≤ ((1:ℝ)/2)^(D*C) := pow_le_pow_left₀ (by
      apply (p.const 0).symm.le.trans
      apply p.mono
      intro i
      split <;> norm_num) h _
    _ = 1 / ((2:ℝ)^D)^C := by rw [pow_mul,one_div,inv_pow,inv_pow,one_div]
    _ ≤ _ := by gcongr
end Directed.Adaptive
