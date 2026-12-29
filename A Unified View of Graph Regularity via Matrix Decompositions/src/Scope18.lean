import GraphRegularity.Bounds
import Strong18
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Learn
open Oracle
variable {V : Type} [Fintype V]

theorem trivial_case {A : Mat V} (ha : ∀ p, 0 ≤ A p) (ht : total A = 0) :
    A = 0 ∧ ∀ S, Dynamic.score A S = 0 := by
  have h : A = 0 := funext fun p =>
    (sum_eq_zero_iff_of_nonneg (fun q _ => ha q)).mp ht p (mem_univ _)
  simp [h,Dynamic.score,rect]

theorem first_step (x : Vec (V × V)) (a : Cut V → Vec (V × V))
    (h : ∀ C, |⟪x,a C⟫| ≤ ‖a C‖) : ‖approx x a 1‖ ≤ 1 := by
  let y := approx x a 1
  have hh : ⟪x - y,y⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hh
  have k : ‖y‖ ^ 2 ≤ ‖y‖ := by
    rw [← hh]
    obtain ⟨c,hc⟩ := expansion x a 1
    rw [Fin.sum_univ_one] at hc
    unfold y
    rw [← hc,inner_smul_right,norm_smul,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)))
  change ‖y‖ ≤ 1
  nlinarith

theorem row {A : Mat V} (ha : ∀ p, 0 ≤ A p) {d : V → ℝ} (hd : ∀ i, degree A i ≤ d i)
    (S T : V → Bool) : rect A (S,T) ≤ ∑ i, if S i then d i else 0 := by
  rw [rect,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  cases h : S i with
  | false => simp [inside,h]
  | true =>
    simp only [ite_true]
    apply le_trans _ (hd i)
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact ha _

theorem single_atom {A : Mat V} (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) (le : ∀ i, degree A i ≤ d i) (C : Cut V) :
    |⟪input A d,atom d C⟫| ≤ ‖atom d C‖ := by
  have he : raw d (input A d) = A := funext fun p => div_mul_cancel₀ _ (root_pos hd p).ne'
  rw [← dual,he]
  have hn : 0 ≤ rect A C := by
    apply sum_nonneg
    intro p _
    split
    · exact ha _
    · exact le_rfl
  have sym : rect A C = rect A (C.2,C.1) := by
    simp only [rect,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have h : A (j,i) = A (i,j) := hs (i,j)
    simp [inside,h,Bool.and_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,sq,EuclideanSpace.real_norm_sq_eq]
  have r := row ha le C.1 C.2
  have t := sym.le.trans (row ha le C.2 C.1)
  apply (mul_le_mul r t hn (hn.trans r)).trans_eq
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  cases h : C.1 i <;> cases g : C.2 j <;> simp [atom,inside,h,g,root_sq hd]

theorem one_round (A : Mat V) (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (ht : 0 < total A) : Pseudo A (coreD A) 1 (2 * total A) := by
  have hd := (theorem14 A ha ht 1).1
  have hv : Nonempty V := by
    by_contra he
    have : IsEmpty V := not_nonempty_iff.mp he
    simp [total] at ht
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have le (i) : degree A i ≤ coreD A i := le_add_of_nonneg_right (div_nonneg ht.le hc.le)
  refine ⟨hd,(mul_le_mul_of_nonneg_left
    (first_step _ _ (single_atom ha hs hd le)) (mass_nn hd)).trans_eq ?_⟩
  rw [mul_one]
  unfold mass coreD
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,meanDegree,
    mul_div_cancel₀ _ hc.ne',two_mul]
  exact congrArg (· + total A) (mass_degree A)

theorem height_budget (k : ℕ) : tower k (k+1) ≤ tw (6*k+5) := by
  simpa only [show k + 5*(k+1) = 6*k+5 by omega] using tower_height k (k+1)

end GraphRegularity.Learn
