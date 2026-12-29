import Spectrum24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

def A (x y : Pt I) : ℝ :=
  (1 - sgn (x.1 (pick C x.2 y.2)) * sgn (y.1 (pick C x.2 y.2))) / 2
def Y (x y : Pt I) : ℝ :=
  ((Fintype.card I:ℝ) - ∑ i, sgn (x.1 i)*sgn (y.1 i))/(2*Fintype.card I)

theorem graph (x y : Pt I) :
    A C x x = 0 ∧ A C x y = A C y x ∧ (A C x y = 0 ∨ A C x y = 1) := by
  have hs : pick C x.2 y.2 = pick C y.2 x.2 := by
    unfold pick;rw [C.comm x.2.1.1,C.comm x.2.1.2];cases x.2.2 <;> cases y.2.2 <;> rfl
  refine ⟨by simp [A,(sign_sgn _).sq],by rw [A,A,hs,mul_comm],?_⟩
  rcases (sign_sgn (x.1 (pick C x.2 y.2))).mul (sign_sgn (y.1 (pick C x.2 y.2))) with e|e <;>
    norm_num [A,e]

theorem regular [Nonempty I] (x : Pt I) : E (A C x) = 1/2 := by
  have e (y : Pt I) : A C x y + A C x ((U C).flip y) = 1 := by
    simp [A,U,bits,toggle,negsgn];ring
  have h : E (A C x) + E (A C x) = 1 := by
    conv_lhs => rhs;unfold E;rw [← Equiv.sum_comp (U C).flip]
    rw [E,← add_div,← sum_add_distrib,sum_congr rfl (fun i _ => e i)]
    exact Ec _
  linarith

theorem mass [Nonempty I] : once (A C) = 1/4 := by simp only [once,regular,Ec];norm_num

theorem entry (x y : Pt I) (p : Idx I) :
    amp C p * mode (U C) (R C) p x y =
    sgn (x.1 p.1) * sgn (y.1 p.1) *
      (coef C p * (table C).f p.2 x.2 * (table C).f p.2 y.2) := by
  simp only [amp,mode,tile,U,R,orient]
  split
  next h => rw [abs_of_neg h];ring
  next h => rw [abs_of_nonneg (le_of_not_gt h)];ring

theorem target : input (U C) (R C) (amp C) (3*Fintype.card I) = (6*(Fintype.card I:ℝ)) • A C := by
  funext x y
  simp only [input,freq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,J,tile,unit,entry]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,spectrum]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  unfold A;ring

theorem projected [Nonempty I] :
    doneP (U C) (R C) (amp C) (3*Fintype.card I) (hot C) = (6*(Fintype.card I:ℝ)) • Y := by
  funext x y
  simp only [doneP,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,J,tile,unit,entry]
  rw [hot,sum_product]
  have z (x) : (table C).f (baseL C) x = 1 := by simp [table,prodSys,kr,baseL,two,C.zero]
  simp only [sum_singleton,z,high,mul_one]
  rw [← sum_mul]
  have hn : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold Y;field_simp;ring
end Walsh
