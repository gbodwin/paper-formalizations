import Scan16
noncomputable section
open Finset
namespace GraphRegularity.ScanFailure
open Appendix

-- Appendix A without rescaling, specialized to the unit diagonal.
def Printed (u v : ℝ) (s t : I → ℝ) (x : Mat I) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ 1 / Real.sqrt (u*v)) ∧
  (∀ j, 0 ≤ t j ∧ t j ≤ 1 / Real.sqrt (u*v)) ∧
  (∀ p, 0 ≤ x p ∧ x p ≤ s p.1 ∧ x p ≤ t p.2) ∧
  (∑ i, s i) = Real.sqrt (u/v) ∧ (∑ j, t j) = Real.sqrt (v/u) ∧
  (∑ p, x p) = Real.sqrt (u*v)

def value (b : Bool) (l : ℝ) (x : Mat I) := ∑ p, (signed b p + l)*x p
def Opt (b : Bool) (l u v : ℝ) (s t : I → ℝ) (x : Mat I) : Prop :=
  Printed u v s t x ∧ ∀ a c y, Printed u v a c y → value b l y ≤ value b l x

variable {u v l : ℝ} {b : Bool} {s t : I → ℝ} {x : Mat I}

theorem positive {a : ℝ} (h : Guess a) : 0 < a := by
  rcases h with rfl|rfl|rfl <;> norm_num

theorem factor (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u*v) * Real.sqrt (u/v) = u := by
  rw [← Real.sqrt_mul (mul_pos hu hv).le,show u*v*(u/v) = u*u by field_simp,
    Real.sqrt_mul_self hu.le]

def scale {α : Type} (a : ℝ) (f : α → ℝ) := fun i => a*f i

theorem scaled (hu : Guess u) (hv : Guess v) :
    let a := Real.sqrt (u*v)
    Printed u v s t x ↔ Feasible unitD u v (scale a s) (scale a t) (scale a x) := by
  intro a
  have pu := positive hu
  have pv := positive hv
  have pa : 0 < a := Real.sqrt_pos.mpr (mul_pos pu pv)
  have e : a * Real.sqrt (v/u) = v := by simpa [a,mul_comm u v] using factor pv pu
  have hu' : a * Real.sqrt (u/v) = u := factor pu pv
  have hh : a * a = u*v := Real.mul_self_sqrt (mul_pos pu pv).le
  have eq1 (y : ℝ) : y ≤ 1/a ↔ a*y ≤ 1 := by rw [le_div_iff₀ pa,mul_comm]
  have eq2 (y : ℝ) : a*y = u ↔ y = Real.sqrt (u/v) :=
    Iff.trans (congrArg (a*y = ·) hu'.symm).to_iff (mul_right_inj' pa.ne')
  have eq3 (y : ℝ) : a*y = v ↔ y = Real.sqrt (v/u) := by
    exact Iff.trans (congrArg (a*y = ·) e.symm).to_iff (mul_right_inj' pa.ne')
  have eq4 (y : ℝ) : a*y = u*v ↔ y = a :=
    Iff.trans (congrArg (a*y = ·) hh.symm).to_iff (mul_right_inj' pa.ne')
  unfold Printed Feasible
  change (∀ i, 0 ≤ s i ∧ s i ≤ 1/a) ∧ (∀ j, 0 ≤ t j ∧ t j ≤ 1/a) ∧ _ ↔ _
  simp only [scale,unitD,one_mul,mul_nonneg_iff_of_pos_left pa,eq1,mul_le_mul_iff_right₀ pa,
    ← mul_sum,eq2,eq3,eq4]
  rfl

theorem scaled_value (pa : 0 < Real.sqrt (u*v)) :
    obj (signed b) unitD l u v (scale (Real.sqrt (u*v)) x) = value b l x := by
  simp only [obj,scale,unitD,mul_one,mul_left_comm _ (Real.sqrt (u*v)),← mul_sum,
    mul_div_cancel_left₀ _ pa.ne',value]

theorem undo {α : Type} (f : α → ℝ) {a : ℝ} (ha : 0 < a) :
    scale a (scale a⁻¹ f) = f := by funext i; simp [scale,ha.ne']

theorem scaled_best (hu : Guess u) (hv : Guess v) :
    let a := Real.sqrt (u*v)
    Opt b l u v s t x ↔ Best b l u v (scale a s) (scale a t) (scale a x) := by
  intro a
  have pa := Real.sqrt_pos.mpr (mul_pos (positive hu) (positive hv))
  constructor
  · intro h
    refine ⟨(scaled hu hv).mp h.1,fun i j y hy => ?_⟩
    have h' := h.2 (scale a⁻¹ i) (scale a⁻¹ j) (scale a⁻¹ y)
      ((scaled hu hv).mpr (by simp only [a,undo _ pa]; exact hy))
    rw [← scaled_value pa,← scaled_value pa (x := x)] at h'
    simpa only [a,undo _ pa] using h'
  intro h
  refine ⟨(scaled hu hv).mpr h.1,fun i j y hy => ?_⟩
  have h' := h.2 _ _ _ ((scaled hu hv).mp hy)
  simpa only [a,scaled_value pa] using h'

theorem exists_opt (b : Bool) (l : ℝ) (hu : Guess u) (hv : Guess v) :
    ∃ s t x, Opt b l u v s t x := by
  have pa := Real.sqrt_pos.mpr (mul_pos (positive hu) (positive hv))
  obtain ⟨s,t,x,h⟩ := attained b l hu hv
  let a := Real.sqrt (u*v)
  exact ⟨scale a⁻¹ s,scale a⁻¹ t,scale a⁻¹ x,(scaled_best hu hv).mpr
    (by simp only [a,undo _ pa]; exact h)⟩

theorem printed_failure (hu : Guess u) (hv : Guess v) (h : Opt b l u v s t x)
    (r q : ℝ) (hc : 0 < size (threshold s r,threshold t q)) :
    let C := (threshold s r,threshold t q)
    3 * scoreOf C ^ 2 ≤ 100 ∧ |scoreOf C| < scoreOf win := by
  have pa := Real.sqrt_pos.mpr (mul_pos (positive hu) (positive hv))
  let a := Real.sqrt (u*v)
  have he (m : I → ℝ) (z : ℝ) : threshold (scale a m) (a*z) = threshold m z := by
    funext i
    simp only [threshold,scale,a,mul_le_mul_iff_right₀ pa]
  have hs := scan_fails ((scaled_best hu hv).mp h) hu hv (a*r) (a*q)
  rw [he,he] at hs
  exact hs hc

theorem correct_branch (l : ℝ) :
    vol unitD win.1 = 2 ∧ vol unitD win.2 = 2 ∧
    ∃ s t x, Opt true l 2 2 s t x ∧ value true l x = 20/3 + 2*l ∧
      ∀ C, 0 < size C → |scoreOf C| + l * Real.sqrt (2*2) < value true l x := by
  have hu : Guess 2 := Or.inr (Or.inl rfl)
  have pa := Real.sqrt_pos.mpr (mul_pos (positive hu) (positive hu))
  let a := Real.sqrt ((2:ℝ)*2)
  have hm : vol unitD target = 2 := by norm_num [vol,unitD,target,I,Fin.sum_univ_succ]
  refine ⟨hm,hm,scale a⁻¹ flat,scale a⁻¹ flat,scale a⁻¹ witness,
    (scaled_best hu hu).mpr (by simp only [a,undo _ pa]; exact optimal l),?_⟩
  rw [← scaled_value pa,show (scale (Real.sqrt (2*2)) (scale a⁻¹ witness)) = witness from
    undo witness pa]
  refine ⟨?_,correct_guess_gap l⟩
  rw [obj_eq valid,gain,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2)]
  ring

end GraphRegularity.ScanFailure
