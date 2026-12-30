import Rates31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Balanced
variable {n K R i m : ℕ}

theorem inequality (hn : 0 < n) (K R : ℕ) :
    q n K R 2 ≤ q n K R 1 := by
  obtain ⟨a,b⟩ := first_ok hn K R
  rw [cube hn]
  simpa using pow_le_pow_of_le_one a.le b (show 1 ≤ 3 by decide)

def Legal (n K R i : ℕ) := ∀ j < i, q n K R (j+1) ≤ q n K R j

theorem legal_two (hn : 0 < n) (K R : ℕ) : Legal n K R 2 := by
  intro j hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simpa [q,mass,quota,hn.ne'] using (first_ok hn K R).2
  exact inequality hn K R

theorem exact (hn : 0 < n) (h : Legal n K R i) :
    density (p n K R) i = q n K R i := by
  apply (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
  rw [mul_comm]
  apply exact_mass hn (by unfold sizeTerm;positivity)
  intro j hj
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp (h j hj)

theorem excluded (hn : 0 < n) (hm : 2 ≤ m) (K R : ℕ) :
    density (p n K R) 2 = density (p n K R) 1 ^ 3 ∧
    ¬ (density (p n K R) 1 = Lanes.q1 m ∧ density (p n K R) 2 = Lanes.q2 m) := by
  have h : density (p n K R) 2 = density (p n K R) 1 ^ 3 := by
    rw [exact hn (legal_two hn K R),exact hn (show Legal n K R 1 from
      fun j hj => legal_two hn K R j (by omega)),cube hn]
  refine ⟨h,?_⟩
  rintro ⟨u,v⟩
  rw [u,v] at h
  exact (lane_gap hm).ne h.symm

theorem increases (hn : 0 < n) (h : mass n K R i < mass n K R (i+1)) :
    mass n K R (i+1) < mass n K R (i+2) := by
  let f := factor (R-4)
  have a : 0 < f i := by unfold f factor;split <;> positivity
  have b : f i ≤ f (i+1) := by
    unfold f factor
    split <;> split
    · exact le_rfl
    · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · omega
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  have g := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (pos hn _ _ _).le (by decide : 2 ≠ 0))
    (Nat.cast_pos.mpr a : (0:ℝ) < f i)
  have k := g.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr b) (by positivity))
  unfold mass
  conv_lhs => rw [quota]
  conv_rhs => rw [quota]
  exact div_lt_div_of_pos_right k (by unfold sizeTerm;positivity)

theorem legal (hn : 0 < n) (hk : 2 ≤ K) (hr : 4 ≤ R) (h : R^K ≤ n) :
    Legal n K R (K+1) := by
  have a := last_quota hn (show 1 ≤ K by omega) (R-4)
  have b : 1 ≤ mass n K R K := by
    have z : 0 < sizeTerm n K (R-4) := by unfold sizeTerm;positivity
    have g : (mass n K R K)^2 * (R:ℝ)^K = sizeTerm n K (R-4) := by
      rw [quota,factor,ite_eq_right (by omega),Nat.sub_add_cancel hr,Nat.cast_pow,div_eq_iff z.ne',one_mul] at a
      exact a
    have v : (R:ℝ)^K ≤ sizeTerm n K (R-4) :=
      (by exact_mod_cast h : (R:ℝ)^K ≤ n).trans (lower hn _ _)
    have t : 1 ≤ (mass n K R K)^2 := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (R:ℝ)^K)
      rw [one_mul,g]
      exact v
    nlinarith [pos hn K R K]
  intro j hj
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mpr
  by_contra! bad
  have grow (l : ℕ) (hl : j ≤ l) : mass n K R l < mass n K R (l+1) := by
    induction l,hl using Nat.le_induction with
    | base => exact bad
    | succ l hl ih => exact increases hn ih
  exact (grow K (by omega)).not_ge (le_trans (le_of_eq a) b)

theorem purchase_budget {V : Type} [Fintype V] (G : Graph V)
    (hn : 0 < Fintype.card V) (K : ℕ) (hr : 4 ≤ R)
    (E : Finset V → Edges V) (base : ∀ A, Local G (subgraph G (E A)) A 1 0 1) (L : ℕ) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, Disjoint (P A B) (E A) ∧ Join G (subgraph G (E A ∪ P A B)) A B L 2 2) ∧
      avg Finset.univ (q (Fintype.card V) K R 1) (fun A =>
        avg A (q (Fintype.card V) K R 1 ^ 2) (fun B => ((P A B).card:ℝ))) ≤
        6 * Z (Fintype.card V) K R := by
  obtain ⟨a,b⟩ := first_ok hn K R
  have c := inequality hn K R
  rw [cube hn] at c
  obtain ⟨P,j,t⟩ := expected_purchase G E base L a b (by positivity) c
  let x := q (Fintype.card V) K R 1
  rw [show x^3/x = x^2 by unfold x; field_simp] at t
  refine ⟨P,j,t.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (by positivity)) (by positivity))
  rw [first hn hr,← size_eq hr]
  have z : 0 < sizeTerm (Fintype.card V) K (R-4) := by unfold sizeTerm;positivity
  exact le_of_eq (by field_simp)
end Balanced
end
