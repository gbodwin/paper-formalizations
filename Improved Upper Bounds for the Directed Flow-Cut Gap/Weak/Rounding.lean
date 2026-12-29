import Weak.Graph
import Weak.Frequency
namespace Directed.LDD
open Finset
variable {E : Type} [Fintype E] {w : E → ℚ} {n : ℕ} {r s : ℚ}

/-- Rounding applied to the input weights, with the small-total case handled separately. -/
def trim (n : ℕ) (s : ℚ) (w : E → ℚ) (i : E) :=
  if 1 ≤ s ∧ 1 ≤ 2*(n+1)*w i then 2*w i else 0

omit [Fintype E] in
theorem trim_bound (hw : ∀ i, 0 ≤ w i) (n : ℕ) (s : ℚ) (i : E) :
    0 ≤ trim n s w i ∧ trim n s w i ≤ 2*w i := by
  unfold trim
  split <;> constructor <;> linarith [hw i]

theorem trim_total (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≤ s^2) (n : ℕ) :
    ∑ i, trim n s w i ≤ (2*s)^2 := by
  apply le_trans (sum_le_sum (s:=univ) fun i _ => (trim_bound hw n s i).2)
  rw [← mul_sum]
  nlinarith

theorem preserve (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2)
    (T : Finset E) (le : T.card ≤ n) (far : 1 ≤ ∑ i ∈ T, w i) :
    1 ≤ ∑ i ∈ T, trim n s w i := by
  have mass := (far.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i))).trans hW
  have hi : 1 ≤ s := by nlinarith
  have pt (i : E) : 2*((n:ℚ)+1)*w i ≤ ((n:ℚ)+1)*trim n s w i+1 := by
    unfold trim
    split
    · linarith
    next no =>
      have := lt_of_not_ge (fun h => no ⟨hi,h⟩)
      linarith
  have y := sum_le_sum (s:=T) (fun i _ => pt i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at y
  have k : (T.card:ℚ) ≤ n := by exact_mod_cast le
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < n+1 by positivity)
  linarith [mul_le_mul_of_nonneg_left far (show (0:ℚ) ≤ 2*(n+1) by positivity)]

def budget (n : ℕ) (r s : ℚ) (w : E → ℚ) (e : E) :=
  trim n s w e * factor n r (2*s)

omit [Fintype E] in
theorem budgets (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hs : 0 ≤ s) (n : ℕ) (e : E) :
    0 ≤ budget n r s w e ∧
    (budget n r s w e ≠ 0 → 1 ≤ 2*((↑(n+1) : ℚ))*budget n r s w e) ∧
    budget n r s w e ≤ 4*w e*factor n r s := by
  have u := trim_bound hw n s e
  have f := factor_nn n hr (show 0 ≤ 2*s by positivity)
  unfold budget
  refine ⟨mul_nonneg u.1 f,?_,?_⟩
  · intro ne
    have a : 1 ≤ s ∧ 1 ≤ 2*((n:ℚ)+1)*w e := by
      by_contra z
      simp [trim,z] at ne
    have one : 1 ≤ factor n r (2*s) :=
      one_le_mul_of_one_le_of_one_le (slack_one _) (le_min hr (by linarith [a.1]))
    rw [trim,ite_eq_left a,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith [a.2]) one
  have q : factor n r (2*s) ≤ 2*factor n r s := by
    unfold factor
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (slack_one _))
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 2)]
    exact min_le_min (by linarith) le_rfl
  exact (mul_le_mul u.2 q f (by linarith [hw e])).trans_eq (by ring)

variable {V : Type} [Fintype V] [LinearOrder V]
theorem vertexBudget (G : V → V → Prop) [DecidableRel G] {w : V → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    Bound (Cuts G w) (budget (Fintype.card V) r s w) := by
  intro c hc
  obtain ⟨X,t,z⟩ := vertexBound G (fun i => (trim_bound hw _ _ i).1) hr hn
    (show 0 ≤ 2*s by positivity) (trim_total hw hW _) c hc
  exact ⟨X,t.of_far (fun a b h T f => preserve hw hs hW T (card_le_univ _) (h T f)),z⟩

theorem edgeBudget [DecidableEq E] (g : Edge.Graph V E)
    (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    Bound (Edge.Cuts g w) (budget (Fintype.card V) r s w) := by
  intro c hc
  obtain ⟨X,t,z⟩ := edgeBound g (fun i => (trim_bound hw _ _ i).1) hr hn
    (show 0 ≤ 2*s by positivity) (trim_total hw hW _) c hc
  refine ⟨X,fun a b h => t a b (fun S f => ?_),z⟩
  obtain ⟨T,sub,v,_,le⟩ := Edge.shrink f
  exact (preserve hw hs hW T le (h T v)).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => (trim_bound hw _ _ i).1))
end Directed.LDD
