import Directed.TieSchedule
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

open scoped Classical
variable {m D C : ℕ} {G} {a : ℝ} {p : Law (Finset V)} {q : Law (List (Finset V))}
theorem half (hl : 1 ≤ a) (hu : a ≤ Fintype.card V) (hd : Fintype.card V ≤ 2^D)
    (hp : 0 < ρ) (he : (Fintype.card V:ℝ)^3 < ρ^m) (run : Original G a ρ p) :
    p.prob (fun u => ((Fintype.card V:ℝ)/a)^3 * (Adaptive.overhead m D ρ)^2 < ((univ \ u).card:ℝ)^2) ≤ 1/2 := by
  have hy : 0 ≤ p.mean Adaptive.bill := (p.const 0).symm.le.trans (p.mono fun _ => bill_nn _)
  refine le_trans (p.prob_mono ?_) (p.markov Adaptive.bill bill_nn (B:=p.mean Adaptive.bill+1) (by positivity) (by linarith))
  intro u bad
  have e := (original_bound hl hu hd hp he run).trans_lt bad
  rw [← bill_eq] at e
  exact lt_of_not_ge fun ge => e.not_ge (pow_le_pow_left₀ (bill_nn u) ge _)

theorem amplify (hl : 1 ≤ a) (hu : a ≤ Fintype.card V) (hd : Fintype.card V ≤ 2^D)
    (hp : 0 < ρ) (he : (Fintype.card V:ℝ)^3 < ρ^m) (run : Schedule G a ρ (D*C) q) :
    q.prob (Fair.bad m D a ρ) ≤ 1/(Fintype.card V:ℝ)^C := by
  have hn : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by norm_num) (hl.trans hu)
  have hn' : (Fintype.card V:ℝ) ≤ 2^D := by exact_mod_cast hd
  calc
    _ ≤ (1/2:ℝ)^(D*C) := run.product (fun u => ((Fintype.card V:ℝ)/a)^3 * (Adaptive.overhead m D ρ)^2 < ((univ \ u).card:ℝ)^2) fun _ r => half hl hu hd hp he r
    _ = 1 / ((2:ℝ)^D)^C := by rw [pow_mul,one_div,inv_pow,inv_pow,one_div]
    _ ≤ _ := by gcongr

noncomputable def finish (z : Law (List (Finset V))) := z.bind fun i => .pure (answer (z.out i))
theorem selected (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : (L:ℝ) ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (hc : 0 < C)
    (run : Schedule G L (logTwo (Fintype.card V)) (rounds (Fintype.card V)*C) q) :
    (∀ i, Program.Transversal G (L:ℝ) ((finish q).out i)) ∧
      (finish q).prob (exceeds (Fintype.card V) m L) ≤ 1/(Fintype.card V:ℝ)^C := by
  let n := Fintype.card V
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hd : n ≤ 2^rounds n := Nat.lt_log2_self.le
  have fail := amplify h1 hu hd (log_pos hn) he run
  have valid := run.valid (zero_lt_one.trans_le h1)
  have good (i : q.I) : q.out i ≠ [] := by
    intro eq
    have eq' := (valid i).1
    rw [eq,List.length_nil] at eq'
    exact (Nat.mul_pos (Nat.succ_pos _) hc).ne eq'
  constructor
  · intro i
    change Program.Transversal G (L:ℝ) (answer (q.out i.1))
    obtain ⟨u,m',eq'⟩ := (answer_spec (good i.1)).1
    rw [eq']
    exact (valid i.1).2 u m'
  rw [Law.prob,finish,Law.chain]
  simp only [Law.pure_mean]
  apply le_trans _ fail
  apply q.mono (f:=fun us => if exceeds n m L (answer us) then 1 else 0)
    (g:=fun us => if Fair.bad m (rounds n) (L:ℝ) (logTwo n) us then 1 else 0)
  intro i
  have hh : exceeds n m L (answer (q.out i)) → Fair.bad m (rounds n) (L:ℝ) (logTwo n) (q.out i) := by
    intro ht u hu'
    have le := (answer_spec (good i)).2 u hu'
    exact lt_of_lt_of_le ht (by gcongr)
  change (if exceeds n m L (answer (q.out i)) then (1:ℝ) else 0) ≤
    (if Fair.bad m (rounds n) (L:ℝ) (logTwo n) (q.out i) then 1 else 0)
  split_ifs with hx hy <;> norm_num
  exact (hy (hh hx)).elim
end Directed.Ties
