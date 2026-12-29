import PublicGoods.Model
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n : ℕ}

abbrev QV (n : ℕ) := Fin n → ℚ
abbrev RV (n : ℕ) := Vec (Fin n)
def liftQ (x : QV n) : RV n := fun i => x i

structure Row (n : ℕ) where
  bias : ℚ
  coeff : QV n

namespace Row
def evalQ (r : Row n) (x : QV n) : ℚ := r.bias + ∑ j, r.coeff j * x j

noncomputable def eval (r : Row n) (x : RV n) : ℝ :=
  r.bias + ∑ j, (r.coeff j : ℝ) * x j

theorem cast_eval (r : Row n) (x : QV n) : (r.evalQ x : ℝ) = r.eval (liftQ x) := by
  simp [evalQ,eval,liftQ,Rat.cast_sum]

def shift (r : Row n) (t : ℚ) : Row n := ⟨r.bias-t,r.coeff⟩

theorem eval_shift (r : Row n) (t : ℚ) (x : RV n) : (r.shift t).eval x = r.eval x - t := by
  simp [eval,shift]
  ring

/-- Freeze one coordinate. -/
def freeze (r : Row n) (i : Fin n) (t : ℚ) : Row n :=
  ⟨r.bias + r.coeff i * t, fun j => if j = i then 0 else r.coeff j⟩

theorem eval_freeze (r : Row n) (x : RV n) (i : Fin n) (s t : ℚ) :
    (r.freeze i s).eval x = (r.freeze i t).eval x + r.coeff i * ((s:ℝ)-t) := by
  simp only [eval,freeze,Rat.cast_add,Rat.cast_mul]
  ring

theorem decompose (r : Row n) (x : RV n) (i : Fin n) :
    r.eval x = (r.freeze i 0).eval x + (r.coeff i : ℝ) * x i := by
  have he (j : Fin n) :
      (r.coeff j : ℝ) * x j =
        ((if j = i then 0 else r.coeff j : ℚ) : ℝ) * x j +
        (if j = i then (r.coeff j : ℝ)*x j else 0) := by
    by_cases h : j = i <;> simp [h]
  unfold eval
  conv_lhs => enter [2]; arg 2; ext j; rw [he]
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq']
  simp [freeze,add_assoc]

theorem frozen_update (r : Row n) (x : RV n) (i : Fin n) (t : ℚ) (s : ℝ) :
    (r.freeze i t).eval (Function.update x i s) = (r.freeze i t).eval x := by
  apply congrArg (fun u : ℝ => ((r.freeze i t).bias : ℝ) + u)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [freeze,h]

theorem eval_update (r : Row n) (x : RV n) (i : Fin n) (s : ℝ) :
    r.eval (Function.update x i s) = (r.freeze i 0).eval x + r.coeff i * s := by
  rw [decompose r _ i,frozen_update,Function.update_self]

def endpoint (r : Row n) (i : Fin n) :=
  r.freeze i (if 0 < r.coeff i then 1 else 0)

theorem eval_endpoint (r : Row n) (i : Fin n) (x : RV n) :
    (r.endpoint i).eval x = (r.freeze i 0).eval x + max (r.coeff i : ℝ) 0 := by
  unfold endpoint
  rw [eval_freeze _ _ _ _ 0]
  by_cases h : 0 < r.coeff i
  · simp [h,max_eq_left (Rat.cast_nonneg.mpr h.le)]
  simp [h,max_eq_right (Rat.cast_nonpos.mpr (le_of_not_gt h))]

/-- Convex combination cancelling the two opposite coefficients. -/
def combine (r s : Row n) (i : Fin n) : Row n :=
  let p := r.coeff i
  let q := -s.coeff i
  let u := r.freeze i 0
  let v := s.freeze i 0
  ⟨(q*u.bias + p*v.bias)/(p+q),fun j => (q*u.coeff j+p*v.coeff j)/(p+q)⟩

theorem eval_combine (r s : Row n) (i : Fin n) (x : RV n) :
    (combine r s i).eval x =
    (-(s.coeff i : ℝ)*(r.freeze i 0).eval x + (r.coeff i : ℝ)*(s.freeze i 0).eval x) /
      ((r.coeff i : ℝ) + -(s.coeff i : ℝ)) := by
  simp only [eval,combine,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_div]
  simp only [div_eq_mul_inv,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

end Row
end PublicGoods.Exact

