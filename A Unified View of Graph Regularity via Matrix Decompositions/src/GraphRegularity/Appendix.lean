import GraphRegularity.Matrix

noncomputable section
open Finset
namespace GraphRegularity.Appendix
variable {V : Type} [Fintype V]

def vol (d : V → ℝ) (S : V → Bool) := ∑ i, if S i then d i else 0

-- LP variables rescaled by √(cS cT). The objective is divided back down.
def Feasible (d : V → ℝ) (u v : ℝ) (s t : V → ℝ) (x : Mat V) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
  (∀ p, 0 ≤ x p ∧ x p ≤ s p.1 ∧ x p ≤ t p.2) ∧
  (∑ i, d i * s i) = u ∧ (∑ j, d j * t j) = v ∧
  (∑ p : V × V, d p.1 * d p.2 * x p) = u * v

def obj (A : Mat V) (d : V → ℝ) (l u v : ℝ) (x : Mat V) : ℝ :=
  (∑ p, (A p + l * (d p.1 * d p.2)) * x p) / Real.sqrt (u * v)

theorem claim20 (A : Mat V) (d : V → ℝ) (l u v : ℝ) (C : Cut V)
    (hu : vol d C.1 = u) (hv : vol d C.2 = v) :
    ∃ s t x, Feasible d u v s t x ∧
      obj A d l u v x = rect A C / Real.sqrt (u*v) + l * Real.sqrt (u*v) := by
  let x : Mat V := fun p => if inside C p then 1 else 0
  have h : (∑ p : V × V, d p.1 * d p.2 * x p) = u * v := by
    rw [← hu, ← hv, vol, vol, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    cases h1 : C.1 i <;> cases h2 : C.2 j <;> simp [x, inside, h1, h2]
  refine ⟨fun i => if C.1 i then 1 else 0, fun j => if C.2 j then 1 else 0, x,
    ⟨?_,?_,?_,?_,?_,h⟩, ?_⟩
  · intro i
    cases h1 : C.1 i <;> simp [h1]
  · intro j
    cases h2 : C.2 j <;> simp [h2]
  · intro p
    cases h1 : C.1 p.1 <;> cases h2 : C.2 p.2 <;> simp [x,inside,h1,h2]
  · simpa [vol,mul_ite] using hu
  · simpa [vol,mul_ite] using hv
  · unfold obj
    simp_rw [add_mul, mul_assoc l, sum_add_distrib, ← mul_sum, h, add_div,
      mul_div_assoc l, Real.div_sqrt]
    simp [rect,x,mul_ite]

abbrev I := Fin 3
def bad : Mat I := fun p => if p.1 = p.2 then -1 else 1
def frac : Mat I := fun p => if p.1 = p.2 then 0 else 2/3
def unitD : I → ℝ := fun _ => 1

theorem feasible_bad :
    Feasible unitD 2 2 (fun _ => 2/3) (fun _ => 2/3) frac := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro p
    unfold frac
    split <;> norm_num
  all_goals norm_num [unitD, frac, Fintype.sum_prod_type, Fin.sum_univ_succ, I]

theorem objective_bad : obj bad unitD 2 2 2 frac = 6 := by
  rw [obj, Real.sqrt_mul_self (by norm_num)]
  norm_num [bad, unitD, frac, Fintype.sum_prod_type, Fin.sum_univ_succ, I]

theorem optimal_bad (s t : I → ℝ) (x : Mat I) (h : Feasible unitD 2 2 s t x) :
    obj bad unitD 2 2 2 x ≤ 6 := by
  have hx : ∑ p, x p = 4 := by simpa [unitD, show (2:ℝ)*2 = 4 by norm_num] using h.2.2.2.2.2
  have ht : (∑ p, (bad p + 2 * (unitD p.1 * unitD p.2)) * x p) ≤ ∑ p, 3 * x p := by
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (h.2.2.1 p).1
    unfold bad unitD
    split <;> norm_num
  rw [← mul_sum,hx] at ht
  rw [obj,Real.sqrt_mul_self (by norm_num)]
  linarith

def count (S : I → Bool) : ℤ := ∑ i, if S i then 1 else 0
def val (C : Cut I) : ℤ :=
  ∑ p : I × I, if inside C p then (if p.1 = p.2 then -1 else 1) else 0

set_option maxHeartbeats 2000000 in
theorem enumeration : ∀ C : Cut I, count C.1 * count C.2 > 0 →
    val C ^ 2 < 4 * (count C.1 * count C.2) := by
  decide +kernel

theorem claim21_false (C : Cut I) (h : 0 < vol unitD C.1 * vol unitD C.2) :
    |rect bad C| / Real.sqrt (vol unitD C.1 * vol unitD C.2) +
    2 * Real.sqrt (2 * 2) < obj bad unitD 2 2 2 frac := by
  have hc (S : I → Bool) : vol unitD S = (count S : ℝ) := by
    simp [vol,unitD,count]
  have hv : rect bad C = (val C : ℝ) := by
    simp [rect,bad,val]
  have ht : rect bad C ^ 2 < 4 * (vol unitD C.1 * vol unitD C.2) := by
    rw [hv,hc,hc]
    rw [hc,hc] at h
    exact_mod_cast enumeration C (by exact_mod_cast h)
  rw [objective_bad,Real.sqrt_mul_self (show (0:ℝ) ≤ 2 by norm_num)]
  have hb : |rect bad C| < 2 * Real.sqrt (vol unitD C.1 * vol unitD C.2) := by
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h.le]
    linarith
  linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr h)).mpr hb]

end GraphRegularity.Appendix
