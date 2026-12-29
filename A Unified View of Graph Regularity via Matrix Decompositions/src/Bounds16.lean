import Instance16
noncomputable section
open Finset
namespace GraphRegularity.ScanFailure
open Appendix

def raw (b : Bool) (x : Mat I) := ∑ p, signed b p * x p
def B (x : Mat I) := x (0,0) + x (0,1) + x (1,0)
def G (x : Mat I) := x (0,2) + x (2,0)
def Best (b : Bool) (l u v : ℝ) (s t : I → ℝ) (x : Mat I) :=
  Feasible unitD u v s t x ∧ ∀ a c y, Feasible unitD u v a c y →
    obj (signed b) unitD l u v y ≤ obj (signed b) unitD l u v x

variable {b : Bool} {l u v : ℝ} {s t : I → ℝ} {x : Mat I}

theorem mass_eq (h : Feasible unitD u v s t x) :
    s 0 + s 1 + s 2 = u ∧ t 0 + t 1 + t 2 = v ∧ (∑ p, x p) = u*v := by
  simpa [unitD,I,Fin.sum_univ_succ,add_assoc] using h.2.2.2

theorem raw_eq (h : Feasible unitD u v s t x) :
    raw true x = 3*(u*v) + G x - 7*B x ∧ raw false x = -raw true x := by
  have ht := (mass_eq h).2.2
  constructor
  · rw [← ht]
    norm_num [raw,signed,A,entries,B,G,I,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  · simp [raw,signed,← sum_neg_distrib]

theorem obj_eq (h : Feasible unitD u v s t x) :
    obj (signed b) unitD l u v x = (raw b x + l * (u*v)) / Real.sqrt (u*v) := by
  simp only [obj,add_mul,sum_add_distrib,mul_assoc l,← mul_sum,h.2.2.2.2.2,raw]

theorem compare_raw (h : Best b l u v s t x) (hp : 0 < u*v)
    {a c : I → ℝ} {y : Mat I} (hy : Feasible unitD u v a c y) : raw b y ≤ raw b x := by
  have hw := h.2 a c y hy
  rw [obj_eq hy,obj_eq h.1,div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hp)] at hw
  exact le_of_add_le_add_right hw

theorem compare_cut (h : Best b l u v s t x) (hp : 0 < u*v)
    (C : Cut I) (hs : vol unitD C.1 = u) (ht : vol unitD C.2 = v) :
    rect (signed b) C ≤ raw b x := by
  obtain ⟨a,c,y,hy,ho⟩ := claim20 (signed b) unitD 0 u v C hs ht
  rw [obj_eq hy,zero_mul,add_zero,zero_mul,add_zero,div_left_inj' (Real.sqrt_pos.mpr hp).ne'] at ho
  exact ho ▸ compare_raw h hp hy

def flat (_ : I) : ℝ := 2/3
def witness (p : I × I) : ℝ := if entries p = -4 then 0 else 2/3

theorem valid : Feasible unitD 2 2 flat flat witness := by
  refine ⟨by norm_num [flat],by norm_num [flat],?_,?_,?_,?_⟩
  · intro p
    unfold witness
    split <;> norm_num [flat]
  all_goals norm_num [flat,witness,entries,I,unitD,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem gain : raw true witness = 40/3 := by
  rw [(raw_eq valid).1]
  norm_num [B,G,witness,entries]

theorem sharp (h : Feasible unitD 2 2 s t x) : raw true x ≤ 40/3 := by
  obtain ⟨hs,ht,hx⟩ := mass_eq h
  rw [(raw_eq h).1]
  norm_num [Fintype.sum_prod_type,I,Fin.sum_univ_succ] at hx
  have hx' := h.2.2.1
  unfold B G
  linarith only [hs,ht,hx,(hx' (0,0)).1,(hx' (0,1)).1,(hx' (1,0)).1,
    (hx' (0,2)).2.1,(hx' (0,2)).2.2,(hx' (1,1)).2.1,(hx' (1,2)).2.1,
    (hx' (2,0)).2.1,(hx' (2,0)).2.2,(hx' (2,1)).2.2,(hx' (2,2)).2.1,(hx' (2,2)).2.2]

theorem optimal (l : ℝ) : Best true l 2 2 flat flat witness := by
  refine ⟨valid,fun a c y hy => ?_⟩
  rw [obj_eq hy,obj_eq valid,gain]
  exact div_le_div_of_nonneg_right (add_le_add_left (sharp hy) _) (Real.sqrt_nonneg _)

theorem correct_guess_gap (l : ℝ) (C : Cut I) (hc : 0 < size C) :
    |scoreOf C| + l * Real.sqrt (2 * 2) < obj (signed true) unitD l 2 2 witness := by
  rw [obj_eq valid,gain,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2)]
  linarith [maximum C hc]

end GraphRegularity.ScanFailure
