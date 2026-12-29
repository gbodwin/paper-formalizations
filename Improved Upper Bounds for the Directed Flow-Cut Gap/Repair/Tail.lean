import Directed.TieEpoch
namespace Directed.Pace
open Finset Adaptive Fair Ties
open scoped Classical
variable {X I : Type} {V : Type} [Fintype V] [LinearOrder V]
  {G : V → V → Prop} [DecidableRel G] {P : Finset (Pair V)}
  {U : Finset V} {w : Weights V} {B : ℝ}

theorem sum_majorant (c : Code X) (ok : c.ok) (g : X → ℝ)
    (s : Finset I) (f : I → X → ℝ) (h : ∀ x, g x ≤ ∑ i ∈ s, f i x) :
    c.val g ≤ ∑ i ∈ s, c.val (f i) := by
  induction c with
  | emit x => exact h x
  | fork q l r il ir =>
    obtain ⟨a,b,u,v⟩ := ok
    have pos : 0 ≤ (q:ℝ) := by exact_mod_cast a
    have rem : 0 ≤ 1-(q:ℝ) := sub_nonneg.mpr (by exact_mod_cast b)
    simp only [Code.val,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (il u) pos) (mul_le_mul_of_nonneg_left (ir v) rem)

theorem blocks {x : ℝ} {k t : ℕ} (p : 0 ≤ x) (u : x ≤ 1)
    (h : 2*(t:ℝ) < k*x) : (1-x)^k ≤ 1/(2:ℝ)^t := by
  have pos : 0 < x := lt_of_le_of_ne p (by intro e; rw [← e,mul_zero] at h; linarith)
  let m := ⌈1/x⌉₊
  have a : 1 ≤ m*x := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have b : (m:ℝ)*x ≤ 2 := by
    have z := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ 1/x by positivity)) pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne'] at z
    linarith
  have n : m*t ≤ k := by
    have y := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) t)
    have z : (↑(m*t):ℝ)*x ≤ k*x := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right z pos
  have low : (2:ℝ) ≤ (1+x)^m :=
    le_trans (by linarith : (2:ℝ) ≤ 1+m*x) (one_add_mul_le_pow (by linarith : -2 ≤ x) m)
  have z : 2*(1-x)^m ≤ (1:ℝ) := by
    have v := mul_le_mul_of_nonneg_right low (pow_nonneg (sub_nonneg.mpr u) m)
    rw [← mul_pow] at v
    exact v.trans (pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith))
  apply (pow_le_pow_of_le_one (sub_nonneg.mpr u) (by linarith : 1-x ≤ 1) n).trans
  rw [pow_mul,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr u) _)) z

theorem ratio (v : OK G P U w B) (p : Pair V) :
    0 ≤ Q P (dist G w) p ∧ Q P (dist G w) p ≤ P.card := by
  refine ⟨sum_nonneg fun _ _ => le_max_left ..,?_⟩
  have e : Q P (dist G w) p ≤ ∑ _ ∈ P, (1:ℝ) := by
    apply sum_le_sum
    intro i m
    exact sub_nonneg.mp (miss_nn (a:=p.1) (b:=p.2) v i m)
  simpa using e
end Directed.Pace
