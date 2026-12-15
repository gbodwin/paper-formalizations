import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An integral form of the Caro–Tuza potential for edges of different sizes.
An edge of size r contributes the factor 1 - t^(r-1) at each of its vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset intervalIntegral
variable {V : Type*} [DecidableEq V]

def w (e : Finset V) := e.card - 1

def survival (S : Finset (Finset V)) (t : ℝ) := ∏ e ∈ S, (1 - t ^ w e)

noncomputable def score (S : Finset (Finset V)) := ∫ t : ℝ in 0..1, survival S t

noncomputable def fee (S : Finset (Finset V)) (e : Finset V) :=
  ∫ t : ℝ in 0..1, survival (S.erase e) t * t ^ w e

omit [DecidableEq V] in
theorem cont (S : Finset (Finset V)) : Continuous (survival S) := by
  unfold survival
  fun_prop

theorem price (S : Finset (Finset V)) (x : ℝ) :
    HasDerivAt (fun t => t * survival S t)
      (survival S x - ∑ e ∈ S, (w e : ℝ) * (survival (S.erase e) x * x ^ w e)) x := by
  have diff (e : Finset V) (_ : e ∈ S) : HasDerivAt (fun t => 1 - t ^ w e)
      (-((w e : ℝ) * x ^ (w e - 1))) x := (hasDerivAt_pow (w e) x).const_sub _
  have prod := HasDerivAt.fun_finsetProd diff
  convert (hasDerivAt_id' x).mul prod using 1 <;> try rfl
  rw [one_mul, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro e _
  change -((w e : ℝ) * (survival (S.erase e) x * x ^ w e)) =
    x * (survival (S.erase e) x * -((w e : ℝ) * x ^ (w e - 1)))
  cases w e with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

theorem balance (S : Finset (Finset V)) :
    score S = (if S = ∅ then 1 else 0) + ∑ e ∈ S, (w e : ℝ) * fee S e := by
  let f (e : Finset V) (t : ℝ) := (w e : ℝ) * (survival (S.erase e) t * t ^ w e)
  have cf (e) : Continuous (f e) :=
    continuous_const.mul ((cont _).mul (continuous_id'.pow _))
  have cg : Continuous (fun t => ∑ e ∈ S, f e t) := continuous_finsetSum _ fun e _ => cf e
  have eq := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun t _ => price S t)
    (((cont S).sub cg).intervalIntegrable _ _)
  rw [integral_sub ((cont S).intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    integral_finsetSum (f := f) (fun e _ => (cf e).intervalIntegrable _ _),
    one_mul,zero_mul,sub_zero] at eq
  have last : survival S 1 = if S = ∅ then 1 else 0 := by
    by_cases h : S = ∅
    · simp [h,survival]
    obtain ⟨e,m⟩ := nonempty_iff_ne_empty.mpr h
    simp only [h, ↓reduceIte]
    exact prod_eq_zero m (by simp)
  rw [last] at eq
  refine (sub_eq_iff_eq_add.mp eq).trans ?_
  unfold f fee
  simp only [intervalIntegral.integral_const_mul]

end OnlineReachabilityPreservers.Larch
