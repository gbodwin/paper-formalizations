import Spanning.Balance

/-! Finite-horizon operational semantics. A vertex trial either retries
within the current group, starts a fresh orientation after correction
failure, or returns an edge and uses the remaining fuel for its continuation.
Out of time counts as failure. -/
namespace Spanning.Sampling.Lottery
open Finset
variable {A : Type} (a : Lottery A)

def runAt (next : A → ℕ → ℚ) : ℕ → ℕ → ℚ
| 0, _ => 1
| t+1, i =>
  let retry := runAt next t
  let start := a.mean retry
  let step := ∑ e ∈ a.edges, a.propose i e * mix (next e t) start (a.keep e)
  mix step (retry i) (a.accept i)

def run (next : A → ℕ → ℚ) (t : ℕ) := a.mean (a.runAt next t)

theorem mix_bound {p x y X Y E c : ℚ} (lo : 1/2 ≤ p) (hi : p ≤ 1)
    (ep : 0 ≤ E) (le : c ≤ 1) (hx : x ≤ X+c*E) (hy : y ≤ Y+E) :
    mix x y p ≤ mix X Y p + ((c+1)/2)*E := by
  have b := mul_le_mul_of_nonneg_left hx ((by norm_num : (0:ℚ) ≤ 1/2).trans lo)
  have d := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hi)
  have f := mul_le_mul_of_nonneg_right lo (mul_nonneg (sub_nonneg.mpr le) ep)
  unfold mix
  linarith

theorem weighted {B : Type} {S : Finset B} {w f g : B → ℚ} {E : ℚ}
    (nn : ∀ i ∈ S, 0 ≤ w i) (unit : ∑ i ∈ S, w i = 1)
    (b : ∀ i ∈ S, f i ≤ g i + E) :
    ∑ i ∈ S, w i * f i ≤ (∑ i ∈ S, w i * g i) + E := by
  have h := sum_le_sum (s := S) (fun i hi => mul_le_mul_of_nonneg_left (b i hi) (nn i hi))
  simp only [mul_add,sum_add_distrib,← sum_mul,unit,one_mul] at h
  exact h

theorem mean_bound {f : A → ℚ} {v : ℕ → ℚ} {E : ℚ}
    (b : ∀ i ∈ a.bins, v i ≤ a.value f i + E) :
    a.mean v ≤ a.avg f + E := by
  rw [← a.balance f]
  exact weighted a.wpos a.wsum b

def err (d t : ℕ) : ℚ := 2^d * (7/8)^t

theorem err_pos (d t : ℕ) : 0 ≤ err d t :=
  mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)

theorem deadline {d : ℕ} {f : A → ℚ} {next : A → ℕ → ℚ}
    (nn : ∀ e ∈ a.edges, 0 ≤ f e)
    (h : ∀ e ∈ a.edges, ∀ t, next e t ≤ f e + err d t) (t : ℕ) :
    a.run next t ≤ a.avg f + err (d+1) t := by
  apply mean_bound
  induction t with
  | zero =>
    intro i hi
    have h1 := a.value_nonneg nn hi
    have h2 : (1:ℚ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
    rw [runAt,err,pow_zero,mul_one]
    linarith
  | succ t ih =>
    intro i hi
    let E := err (d+1) t
    have ep := err_pos (d+1) t
    have fresh := a.mean_bound ih
    let g := fun e => mix (next e t) (a.mean (a.runAt next t)) (a.keep e)
    have small : ∀ e ∈ a.edges,
        g e ≤ mix (f e) (a.avg f) (a.keep e) + 3/4*E := by
      intro e he
      have last : next e t ≤ f e + (1/2)*E := by
        have eq : (1/2)*E = err d t := by unfold E err; ring
        rw [eq]
        exact h e he t
      have m := mix_bound (a.correction e he).1 (a.correction e he).2 ep
        (by norm_num : (1:ℚ)/2 ≤ 1) last fresh
      norm_num at m
      exact m
    have step : (∑ e ∈ a.edges, a.propose i e * g e) ≤ a.value f i + 3/4*E :=
      weighted (a.nonneg i hi) (a.distrib i hi) small
    have z := mix_bound (a.inner i hi).1 (a.inner i hi).2 ep
      (by norm_num : (3:ℚ)/4 ≤ 1) step (ih i hi)
    rw [runAt]
    apply z.trans
    exact le_of_eq (by unfold mix err; ring)

end Spanning.Sampling.Lottery
