import Directed.ZeroRun
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w z d : Weights V} {B b ρ F ε T : ℝ}
  {G : V → V → Prop} [DecidableRel G] {h r D k : ℕ}

def allowance (n D : ℕ) (F T : ℝ) := n*T+2*F*bank D
def account (G : V → V → Prop) [DecidableRel G] (F T : ℝ) (D k : ℕ)
    (P : Finset (Pair V)) (U : Finset V) (w : Weights V) :=
  bill U + k*allowance (Fintype.card V) D F T + 2*F*potential G F D P U (dist G w)

variable (cfg : Settings (Fintype.card V) h r D ε T ρ F)
include cfg

theorem reserve (ht : 0 ≤ T) : bill U ≤ account G F T D k P U w := by
  have hf := cfg.fee
  have ha : 0 ≤ allowance (Fintype.card V) D F T := by unfold allowance bank; positivity
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) ha))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (bounds cfg.hn).1))

theorem expected {p : Law (Finset V)} (run : Run G ρ P U w B p)
    (v : OK G P U w B) (hb : 0 ≤ B) (ht : 4^k*B ≤ T)
    (hw : W P U w < ρ^k) : p.mean bill ≤ account G F T D k P U w := by
  have hf := cfg.fee
  have hr := cfg.scale
  have ht0 : 0 ≤ T := le_trans (by positivity) ht
  induction run generalizing k with
  | done => rw [Law.pure_mean]; exact reserve cfg ht0
  | @draw P U w B z b pick t q rest ih =>
    have hzless : 0 < W P U w ∨ W P U w = 0 := (W_nn v).lt_or_eq.imp_right Eq.symm
    rcases hzless with pos | zero
    case inr => exact (zero_run (.draw pick t q rest) hr v hb zero).trans (reserve cfg ht0)
    have h1 : B ≤ T := (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := k))).trans ht
    cases pick with
    | stay m e =>
      obtain ⟨j,hj,lt,hne⟩ := witness cfg v hb h1 m e pos
      have drift := drift_at v hf.le t j hj lt hne
      let d := dist G w
      let f := fun x => account G F T D k (tail P x) (rem U w d x) w
      apply (continuation t q f ?_).trans
      · unfold f account
        rw [Law.add,Law.add,Law.const,Law.mul,bill_next]
        unfold tail rem d
        dsimp only at drift
        linarith only [drift]
      intro i
      exact ih i (v.shrink (erase_subset ..) sdiff_subset) hb ht
        ((W_mono v (erase_subset ..) sdiff_subset).trans_lt hw)
    | adopt m e =>
      cases k with
      | zero =>
        rw [pow_zero] at hw
        apply le_trans _ (reserve cfg ht0)
        exact zero_after m.valid (by positivity) t q
          (fun i => zero_run (rest i) hr) (min_zero v hb m hw)
      | succ k =>
        rw [pow_succ,mul_assoc] at ht
        rw [pow_succ'] at hw
        have hnew := lt_of_mul_lt_mul_left (e.trans hw) hr.le
        let a := allowance (Fintype.card V) D F T
        let d := dist G z
        let f := fun x => bill (rem U z d x) + k*a + 2*F*bank D
        apply (continuation t q f ?_).trans
        · unfold f account
          rw [Law.add,Law.add,Law.const,Law.const,bill_next,Nat.cast_succ]
          have hh : 4*B ≤ T :=
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := k))).trans ht
          have hc := (charge_le m.valid (by positivity) t).trans
            (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
          have hpot : 0 ≤ 2*F*potential G F D P U (dist G w) :=
            mul_nonneg (by positivity) (bounds cfg.hn).1
          unfold a allowance
          linarith only [hc,hpot]
        intro i
        refine (ih i (m.valid.shrink (erase_subset ..) sdiff_subset) (by positivity) ht
          ((W_mono m.valid (erase_subset ..) sdiff_subset).trans_lt hnew)).trans ?_
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bounds cfg.hn).2 (by positivity))
end Directed.Adaptive
