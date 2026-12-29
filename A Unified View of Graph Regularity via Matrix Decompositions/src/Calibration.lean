import Rounds19
import Edges20
import GraphRegularity.Reconcile
import T13

noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Calibration

/-- Theorem 18 with the paper's tolerance, for all finite shapes. -/
theorem tensor {s : Type} [Fintype s] {n : s → ℕ}
    (T : Vec (Index n)) {ε : ℝ} (he : 0 < ε) :
    ∃ i : ℕ, (i : ℝ) < 1 / ε^2 ∧ ∃ (C : Fin i → Box n) (c : Fin i → ℝ),
      ∀ b : Box n, |∑ p, if ∀ j, b j (p j) then
        T p - (∑ t, c t • boxAtom (C t)) p else 0| ≤
          ε * ‖T‖ * Real.sqrt (∏ j, (n j : ℝ)) := by
  obtain ⟨i,hi,C,c,h⟩ := theorem18 T _ (rounds_pos he)
  refine ⟨i,Nat.lt_ceil.mp hi,C,c,fun b => ?_⟩
  rw [mul_assoc]
  exact accuracy he (abs_nonneg _) (h b)

def weakSteps (ε : ℝ) (s : ℕ) := min s (⌊1 / ε^2⌋₊ / 2)
def strongSteps (ε : ℝ) (s : ℕ) := (min s ⌊1 / ε^2⌋₊ - 4) / 5

variable {a C ε : ℝ} {s : ℕ}

/-- The inverse-square scale can be smaller by any fixed factor a ≥ 1. -/
theorem cover (ha : 1 ≤ a) (hs : 1 / ε^2 ≤ a * (s+1))
    {h : ℕ} (hh : min s ⌊1 / ε^2⌋₊ + 1 ≤ 16 * h) :
    1 / ε^2 ≤ 16 * a * h := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have h1 : 1 / ε^2 ≤ a * ((min s ⌊1 / ε^2⌋₊ : ℕ) + 1 : ℕ) := by
    rcases le_total s ⌊1 / ε^2⌋₊ with h|h
    · rw [min_eq_left h]
      simpa only [Nat.cast_add,Nat.cast_one] using hs
    · rw [min_eq_right h]
      apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) ha)
      push_cast
      exact (Nat.lt_floor_add_one _).le
  apply h1.trans
  rw [mul_comm 16 a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) ha'

theorem scaled (he : 0 < ε) (ha : 1 ≤ a) {h : ℕ}
    (hh : 1 / ε^2 ≤ 16 * a * h) :
    1 ≤ Real.sqrt h * (4*a*ε) := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have q := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 16 * a * h * ε^2 := q
    _ ≤ 16 * a^2 * h * ε^2 := by
      gcongr
      nlinarith
    _ = _ := by ring

variable {V : Type} [Fintype V]

/-- Count every undirected edge, including each loop, once. -/
def W (G : Graph V) := Calibrated.weight G.adj

theorem weight_eq (G : Graph V) : W G = FiniteUpper.edges G := by
  unfold W Calibrated.weight total FiniteUpper.edges
  have diag : (∑ i, G.adj (i,i)) =
      ∑ p : V × V, if p.1 = p.2 then G.adj p else 0 := by
    rw [Fintype.sum_prod_type]
    simp
  rw [diag,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro p _
  split <;> ring

theorem weight_nonneg (G : Graph V) : 0 ≤ W G :=
  (weight_eq G).symm ▸ FiniteUpper.edges_nonneg G

/-- Corrected Lemma 10. The symmetric signed approximation uses the
original witness. The term count is uniform even for a longer prefix. -/
theorem signed (G : Graph V) {d : V → ℝ} (he : 0 < ε)
    (ha : 1 ≤ a) (hs : 1 / ε^2 ≤ a * s) (hc : 0 ≤ C)
    (pr : Pseudo G.adj d s (C * W G)) :
    ∃ (i : ℕ) (M : Mat V), (∀ v, 0 < d v) ∧
      Positive.SignedExpansion M (Bool × Fin i) ∧
      (Fintype.card (Bool × Fin i) : ℝ) < 2 / ε^2 ∧
      (∀ p, M p.swap = M p) ∧
      ∀ D, |rect (G.adj - full d M) D| ≤ 4*a*ε*(C * W G) := by
  let r := min s (rounds ε)
  have hr1 : 1 / ε^2 ≤ a * r := by
    rcases le_total s (rounds ε) with h|h
    · simpa only [r,min_eq_left h] using hs
    · rw [show r = rounds ε from min_eq_right h]
      exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ha)
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hr1
    exact (not_le_of_gt (by positivity : 0 < 1 / ε^2)) hr1
  obtain ⟨i,hi,M,_,_,_,_,exp,sym,err,_⟩ :=
    signed_and_partition G hr (pseudo_mono _ pr (min_le_left _ _))
  refine ⟨i,Positive.sym M,pr.1,exp,?_,sym,fun D => ?_⟩
  · have h : (i:ℝ) < 1 / ε^2 := Nat.lt_ceil.mp (hi.trans_le (min_le_right _ _))
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    linarith only [mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 2),
      show 2 * (1 / ε^2) = 2 / ε^2 by ring]
  · have ha' : 0 ≤ a := zero_le_one.trans ha
    have u : 1 ≤ Real.sqrt r * (4*a*ε) := scaled he ha (hr1.trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt r)
    apply (err D).trans
    rw [mul_comm _ (Real.sqrt r),← mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hc (weight_nonneg G)) u

end GraphRegularity.Calibration
