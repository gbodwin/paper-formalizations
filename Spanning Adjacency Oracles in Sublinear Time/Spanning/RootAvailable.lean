import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Spanning.Analysis

/-- Analysis only. The numerical machine does not receive a real root. -/
theorem root_available (x : ℝ) (k : ℕ) (p : 0 ≤ x) (q : 0 < k) :
    ∃ y : ℝ, 0 ≤ y ∧ y^k = x ∧ (1 ≤ x → 1 ≤ y) := by
  have cont : Continuous (fun y : ℝ => y^k) := continuous_id.pow k
  by_cases a : 1 ≤ x
  · have v : x ≤ x^k := by
      simpa using pow_le_pow_right₀ a (show 1 ≤ k from q)
    obtain ⟨y,h,e⟩ := intermediate_value_Icc a cont.continuousOn
      (show x ∈ Set.Icc ((1:ℝ)^k) (x^k) from ⟨by simpa using a,v⟩)
    exact ⟨y,zero_le_one.trans h.1,e,fun _ => h.1⟩
  · obtain ⟨y,h,e⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) cont.continuousOn
      (show x ∈ Set.Icc ((0:ℝ)^k) (1^k) from
        ⟨by simpa [zero_pow q.ne'] using p,by simpa using (lt_of_not_ge a).le⟩)
    exact ⟨y,h.1,e,fun b => (a b).elim⟩

noncomputable def root (x : ℝ) (k : ℕ) :=
  if h : 0 ≤ x ∧ 0 < k then (root_available x k h.1 h.2).choose else 0

theorem root_spec {x : ℝ} {k : ℕ} (p : 0 ≤ x) (q : 0 < k) :
    0 ≤ root x k ∧ root x k ^ k = x ∧ (1 ≤ x → 1 ≤ root x k) := by
  rw [root,dite_eq_left (And.intro p q)]
  exact (root_available x k p q).choose_spec

theorem root_nat {n k : ℕ} (hn : 1 ≤ n) (q : 0 < k) :
    1 ≤ root n k ∧ root n k ^ k = n := by
  obtain ⟨_,b,c⟩ := root_spec (Nat.cast_nonneg (α := ℝ) n) q
  exact ⟨c (by exact_mod_cast hn),b⟩

end Spanning.Analysis
