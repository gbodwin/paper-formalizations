import Cycle25
import GraphRegularity.First
noncomputable section
open Finset
namespace GraphRegularity.Cycle25
open Appendix

def x : Mat V := fun p => 2/5 * G p
def flat (_ : V) : ℝ := 2/5

theorem graph_facts : (∀ p, G p = 0 ∨ G p = 1) ∧ (∀ p, G p.swap = G p) ∧
    (∀ i, G (i,i) = 0) ∧ (∀ i, ∑ j, G (i,j) = 2) := by
  refine ⟨fun p => ?_,fun p => ?_,fun i => ?_,fun i => ?_⟩
  · unfold G; split <;> simp
  · simp [G,edge,or_comm]
  · have h : ∀ i : V, ¬edge (i,i) := by decide +kernel
    simp [G,h]
  · have he : ∀ i : V, (∑ j : V, if edge (i,j) then (1:ℤ) else 0) = 2 := by decide +kernel
    simpa [G] using congrArg (fun z : ℤ => (z:ℝ)) (he i)

theorem totalG : total G = 10 := by
  rw [total,Fintype.sum_prod_type]
  simp only [graph_facts.2.2.2,sum_const,card_univ,nsmul_eq_mul]
  norm_num [V]

theorem residual_zero : total R = 0 := by
  rw [total]
  simp only [R,sum_sub_distrib,show (∑ p, G p) = 10 from totalG,sum_const,
    card_univ,Fintype.card_prod,nsmul_eq_mul]
  norm_num [V]

theorem margins :
    (∀ p, flat p.1 + flat p.2 - 1 ≤ x p) ∧
    (∀ i, ∑ j, x (i,j) = 2 * flat i) ∧ (∀ j, ∑ i, x (i,j) = 2 * flat j) := by
  have h (i) : ∑ j, x (i,j) = 2 * flat i := by
    simp only [x,← mul_sum,graph_facts.2.2.2,flat]; ring
  refine ⟨fun p => ?_,h,fun j => ?_⟩
  · rcases graph_facts.1 p with e|e <;> norm_num [x,flat,e]
  · have e (i) : x (i,j) = x (j,i) :=
      congrArg (fun w : ℝ => 2/5*w) (graph_facts.2.1 (j,i))
    simp_rw [e]
    exact h j

theorem feasible : Feasible d 2 2 flat flat x := by
  refine ⟨by norm_num [flat],by norm_num [flat],fun p => ?_,?_,?_,?_⟩
  · rcases graph_facts.1 p with e|e <;> norm_num [x,flat,e]
  · norm_num [flat,d,V]
  · norm_num [flat,d,V]
  · simp only [d,one_mul,x,← mul_sum,show (∑ p, G p) = 10 from totalG]; norm_num

theorem value (l : ℝ) : obj R d l 2 2 x = 6/5 + 2*l := by
  have h (p) : (R p + l*(d p.1*d p.2))*x p = ((3/5+l)*(2/5))*G p := by
    rcases graph_facts.1 p with e|e <;> simp [x,d,R,e]; ring
  rw [obj,Real.sqrt_mul_self (by norm_num)]
  simp_rw [h,← mul_sum,show (∑ p, G p) = 10 from totalG]
  ring

theorem optimal (l : ℝ) {s t y} (hf : Feasible d 2 2 s t y) :
    obj R d l 2 2 y ≤ obj R d l 2 2 x := by
  have h : ∑ p, (R p + l*(d p.1*d p.2))*y p ≤ ∑ p, (3/5+l)*y p := by
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (hf.2.2.1 p).1
    rcases graph_facts.1 p with e|e <;> simp [d,R,e] <;> norm_num
  have hy : ∑ p, y p = 2*2 := by simpa [d] using hf.2.2.2.2.2
  rw [← mul_sum,hy] at h
  rw [value,obj,Real.sqrt_mul_self (by norm_num)]
  linarith

theorem gap (l : ℝ) (C : Cut V) (h : 0 < vol d C.1*vol d C.2) :
    |rect R C| / Real.sqrt (vol d C.1*vol d C.2) + 2*l < obj R d l 2 2 x := by
  rw [value,add_lt_add_iff_right,(div_lt_iff₀ (Real.sqrt_pos.mpr h))]
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h.le]
  linarith only [squared C,h]

end GraphRegularity.Cycle25
