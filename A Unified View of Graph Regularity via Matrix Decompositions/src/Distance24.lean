import Prefix24
import Crossing24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

open Wrap
def mismatch (i : I × Bool) : Box (Pt I) (Pt I) :=
  ⟨fun x => x.1 i.1 = i.2,fun y => y.1 i.1 = !i.2,(Fintype.card I:ℝ)⁻¹⟩

theorem mismatch_value :
    value (mismatch (I:=I)) = Function.uncurry Y := by
  funext p
  obtain ⟨x,y⟩ := p
  have e (i : I) : (mismatch (i,true)).atP (x,y) + (mismatch (i,false)).atP (x,y) =
      (1-sgn (x.1 i)*sgn (y.1 i))/(2*Fintype.card I) := by
    simp only [Box.atP,Box.hit,mismatch]
    rcases Bool.eq_false_or_eq_true (x.1 i) with a|a <;> rcases Bool.eq_false_or_eq_true (y.1 i) with b|b <;> norm_num [a,b,sgn] <;> ring
  rw [value,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,e,← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Function.uncurry,Y]

variable [Nonempty I]
include C in
theorem balanced (i : I) (b : Bool) :
    E (fun x : Pt I => @ite ℝ (x.1 i=b) (Classical.propDecidable _) 1 0) = 1/2 := by
  have e : (fun x : Pt I => @ite ℝ (x.1 i=b) (Classical.propDecidable _) 1 0) =
      band ((U C).u (i,baseL C)) (sgn b) := by
    funext x
    simp only [band,U,baseL,table,prodSys,kr,C.zero,two]
    cases b <;> rcases Bool.eq_false_or_eq_true (x.1 i) with h|h <;> norm_num [sgn,h]
  rw [e,band_mean]

theorem exact_mass (i : I × Bool) :
    |(mismatch i).c| * E (fun x => if (mismatch i).row x then 1 else 0) *
      E (fun y => if (mismatch i).col y then 1 else 0) =
      once (A C) / Fintype.card I := by
  simp only [mismatch,mass,abs_inv,Nat.abs_cast]
  erw [balanced C i.1 i.2,balanced C i.1 (!i.2)]
  ring

def pt (x : I → Bool) : Pt I := (x,baseL C)
def anti (x : I → Bool) : Pt I := (fun i => !(x i),baseL C)
theorem anti_one (x : I → Bool) : Y (pt C x) (anti C x) = 1 := by
  have hm : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Y,pt,anti,negsgn,mul_neg,(sign_sgn _).sq,sum_const,card_univ,nsmul_eq_mul]
  field_simp;ring

theorem separate : Separate (Function.uncurry Y) (pt C) (anti C) := by
  refine ⟨fun i => by simp [anti_one],?_⟩
  intro x y h
  change Y (pt C x) (anti C y) = Y (pt C x) (anti C x) at h
  rw [anti_one,Y] at h
  have hm : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [div_eq_iff (by positivity)] at h
  simp only [pt,anti,negsgn,mul_neg,sum_neg_distrib] at h
  have hs : (∑ i,sgn (x i)*sgn (y i)) = ∑ _i : I,(1:ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul];linarith
  have hl (i : I) (_ : i ∈ univ) : sgn (x i)*sgn (y i) ≤ 1 := by
    rcases (sign_sgn (x i)).mul (sign_sgn (y i)) with e|e <;> norm_num [e]
  funext i
  have t := (sum_eq_sum_iff_of_le hl).mp hs i (mem_univ _)
  cases a : x i <;> cases b : y i <;> norm_num [a,b,sgn] at t <;> rfl
end Walsh
