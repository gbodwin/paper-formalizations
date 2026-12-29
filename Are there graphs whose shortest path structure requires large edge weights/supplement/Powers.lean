import Systems
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
set_option autoImplicit false
namespace BBW.Extra
open Filter

/-- Arbitrary fixed polynomial budgets including the cost of completing support.
n ≤ 100 N² covers all the exponents in the paper once N is positive. -/
theorem dominates (C : ℝ) (hc : 0 < C) (d : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ T : ℕ, ∀ N n : ℕ, T ≤ N → n ≤ 100*N^2 →
     ((n:ℝ)+1)*(C*n^d) < b^N := by
  let A := 101*C*100^d
  have pa : 0 < A := by unfold A; positivity
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (2*d+2) hb
  obtain ⟨T,hT⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (one_div_pos.mpr pa)))
  refine ⟨T+1,?_⟩
  intro N n hn le
  have nb : (n:ℝ) ≤ 100*(N:ℝ)^2 := by exact_mod_cast le
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2 : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ h1
  have l : (n:ℝ)+1 ≤ 101*(N:ℝ)^2 := by linarith
  have t : (N:ℝ)^(2*d+2) / b^N < 1/A := hT N (by omega)
  have pb := zero_lt_one.trans hb
  have e := (div_lt_div_iff₀ (by positivity : 0 < b^N) pa).mp t
  calc
    _ ≤ (101*(N:ℝ)^2)*(C*(100*(N:ℝ)^2)^d) :=
      mul_le_mul l (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) nb d) hc.le)
        (by positivity) (by positivity)
    _ = (N:ℝ)^(2*d+2)*A := by unfold A; rw [pow_add,pow_mul,mul_pow]; ring
    _ < _ := by simpa using e

/-- The strict system separation holds for directed and undirected graphs even
when the realizing support can change. -/
theorem systemClasses (C : ℝ) (hc : 0 < C) (d : ℕ) (und : Bool) :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n →
      ∃ (W : Type) (f : Fintype W) (E : W → W → Prop) (g : Weight W),
        @Fintype.card W f = n ∧ (und = true → SymmetricGraph E g) ∧ Positive E g ∧
        ∀ F h t, Includes E F g h → Aspect F h t → C*(n:ℝ)^d < t := by
  obtain ⟨T,hT⟩ := dominates C hc d (by norm_num : (1:ℝ) < 2)
  refine ⟨10*T+20,?_⟩
  intro n hn
  let N := if und then n/10 else n/6
  have weak : WeakLower n 1 (2^N) und := by
    cases und
    · exact commonDirected n (by omega) 1
    · exact commonUndirected n (by omega) 1 (by norm_num)
  obtain ⟨W,f,E,g,num,sym,pg,force⟩ := differentSupports weak
  have bounds : T ≤ N ∧ n ≤ 100*N := by unfold N; split <;> omega
  have sq : n ≤ 100*N^2 := by nlinarith [bounds.2, Nat.le_self_pow (by decide : 2 ≠ 0) N]
  refine ⟨W,f,E,g,num,sym,pg,?_⟩
  intro F h t inc ar
  exact lt_of_mul_lt_mul_left ((hT N n bounds.1 sq).trans_le (force F h t inc ar))
    (by positivity)

theorem pointwisePolynomial (C : ℝ) (hc : 0 < C) (d : ℕ) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
    Preserves (@Cycles.Directed.D N) (Split.W Split.fast) (Split.W Split.slow) ∧
    Aspect (@Cycles.Directed.D N) (Split.W Split.slow) ((N:ℝ)+1) ∧
    ∀ F h t, Includes (@Cycles.Directed.D N) F (Split.W Split.fast) h →
      Aspect F h t → C*(((N:ℝ)+1)*3)^d < t := by
  obtain ⟨T,hT⟩ := dominates C hc d (by norm_num : (1:ℝ) < 2)
  refine ⟨T+1,?_⟩
  intro N hn
  obtain ⟨_,_,p,ar,force⟩ := pointwise N
  refine ⟨p,ar,?_⟩
  intro F h t inc ah
  have s := hT N ((N+1)*3) (by omega) (by nlinarith)
  push_cast at s
  exact lt_of_mul_lt_mul_left (s.trans_le (force F h t inc ah)) (by positivity)
end BBW.Extra
