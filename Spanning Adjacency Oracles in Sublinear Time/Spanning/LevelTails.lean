import Spanning.LevelPowers
import Spanning.LevelCoin

namespace Spanning.Levels
open Finset
variable {K A : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype A]
  {m j d B : ℕ} {p : K}

theorem high_count (μ : Law K A) (f : A → ℕ) (pos : 0 < p) (sp : p ≤ 1)
    (mom : μ.mean (fun a => (2:K)^f a) = (1+p)^m)
    (rate : m*p ≤ B) (j : ℕ) :
    μ.prob (fun a => 4*B+j < f a) ≤ 1/(2:K)^j := by
  have t := μ.markov (P := fun a => 4*B+j < f a)
    (g := fun a => (2:K)^f a) (r := 2^(4*B+j))
    (fun _ => by positivity) (fun _ h => pow_le_pow_right₀ (by norm_num) h.le)
  rw [mom,pow_add] at t
  have u := t.trans (growth_rate pos sp rate)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:K)^(4*B))
  rw [mul_one]
  exact le_trans (le_of_eq (by ring)) u

theorem low_count (μ : Law K A) (f : A → ℕ) (hp : 0 ≤ p) (sp : p ≤ 1)
    (mom : μ.mean (fun a => ((2:K)⁻¹)^f a) = (1-p/2)^m)
    (enough : 2 ≤ d*p) (le : d*(B+j) ≤ m) :
    μ.prob (fun a => f a < B) ≤ 1/(2:K)^j := by
  have t := μ.markov (P := fun a => f a < B)
    (g := fun a => ((2:K)⁻¹)^f a) (r := (2⁻¹)^B)
    (fun _ => by positivity) (fun _ h => pow_le_pow_of_le_one (by positivity)
      (by norm_num) h.le)
  rw [mom,inv_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at t
  have u := block_decay (show 0 ≤ p/2 by linarith) (by linarith)
    (show 1 ≤ d*(p/2) by linarith) le
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right t (by positivity : (0:K) ≤ 2^j)).trans
  rw [pow_add] at u
  exact le_trans (le_of_eq (by ring)) u

theorem selected_tail [DecidableEq A] (b : Bias K) (S : Finset A)
    (enough : 2 ≤ d*b.p) (le : d*(B+j) ≤ S.card) :
    (b.coins A).prob (fun a => (S.filter fun i => a i).card < B) ≤ 1/(2:K)^j := by
  apply low_count _ _ b.pos.le b.small _ enough le
  rw [b.moment]
  congr 1
  ring

end Spanning.Levels
