import Spanning.Early

/-! Simultaneous cap on both levels. The probability that one sample runs
beyond k attempts or any of those attempts uses more than k vertex draws
is at most 3 / 2^k. This also controls the total number of probes. -/
namespace Spanning.Sampling
open Finset
variable {A : Type}

def keepMass (E : Finset A) (f c : A → ℚ) := ∑ e ∈ E, f e * c e

theorem split_mass {E : Finset A} {f : A → ℚ} (c : A → ℚ) :
    keepMass E f c + keepMass E f (fun e => 1-c e) = ∑ e ∈ E, f e := by
  rw [keepMass,keepMass,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem compare_mass {E : Finset A} {f z c : A → ℚ} {l : ℚ}
    (nn : 0 ≤ l) (dom : ∀ e ∈ E, 0 ≤ f e ∧ l*f e ≤ z e ∧ z e ≤ f e)
    (test : ∀ e ∈ E, 0 ≤ c e) :
    0 ≤ keepMass E z c ∧ l * keepMass E f c ≤ keepMass E z c := by
  constructor
  · exact sum_nonneg fun e h => mul_nonneg
      ((mul_nonneg nn (dom e h).1).trans (dom e h).2.1) (test e h)
  · rw [keepMass,mul_sum]
    exact sum_le_sum fun e h => (mul_assoc l (f e) (c e)).ge.trans
      (mul_le_mul_of_nonneg_right (dom e h).2.1 (test e h))

theorem cap_estimate {E : Finset A} {f z c : A → ℚ} (k : ℕ)
    (full : ∑ e ∈ E, f e = 1)
    (dom : ∀ e ∈ E, 0 ≤ f e ∧ (1-1/(2:ℚ)^k)*f e ≤ z e ∧ z e ≤ f e)
    (test : ∀ e ∈ E, 0 ≤ c e ∧ c e ≤ 1)
    (prob : 1/2 ≤ keepMass E f c ∧ keepMass E f c ≤ 1) :
    (1 - finished (keepMass E z c) (keepMass E z (fun e => 1-c e)) k) * 2^k ≤ 3 := by
  let l := 1-1/(2:ℚ)^k
  have nn : 0 ≤ l := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (pow_pos (by norm_num : (0:ℚ)<2) k),one_mul]
    exact one_le_pow₀ (by norm_num)
  have g := compare_mass (c := c) nn dom (fun e h => (test e h).1)
  have r := compare_mass (c := fun e => 1-c e) nn dom
    (fun e h => sub_nonneg.mpr (test e h).2)
  apply two_loops g.1 r.1 _ prob.1 prob.2 k g.2
  · have eq : 1-keepMass E f c = keepMass E f (fun e => 1-c e) := by
      have w := split_mass (E := E) (f := f) c
      rw [full] at w
      linarith
    rw [eq]
    exact r.2
  · rw [split_mass]
    exact (sum_le_sum fun e h => (dom e h).2.2).trans full.le

variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {b L : ℕ} {a : Index (Vertex n)}

theorem sampler_tail (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) (k : ℕ) :
    let E := State.pool I.graph s b
    let z := rapid I s b L a k
    let c := fun e => 1/(copies s b e : ℚ)
    (1 - finished (keepMass E z c) (keepMass E z (fun e => 1-c e)) k) * 2^k ≤ 3 := by
  intro E z c
  apply cap_estimate k (raw_total ok large live) (fun _ h => rapid_bounds ok large k h) _
    (uniform_return ok large live).1
  intro e he
  have one : (1:ℚ) ≤ copies s b e := by exact_mod_cast (copies_valid he).1
  exact ⟨one_div_nonneg.mpr (zero_le_one.trans one),
    (div_le_iff₀ (zero_lt_one.trans_le one)).mpr (by rwa [one_mul])⟩

end Spanning.Sampling
