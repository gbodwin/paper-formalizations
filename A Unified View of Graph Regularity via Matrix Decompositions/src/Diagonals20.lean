import Limits20
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Calibrated
variable {V : Type} [Fintype V]

def cell (i j : V) : Cut V := (fun x => decide (x=i),fun y => decide (y=j))

theorem singleton_test (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v) (i j : V) :
    |A (i,j)| ≤ ‖approx (input A d) (atom d) 1‖ * root d (i,j) := by
  have test : rect A (cell i j) = A (i,j) := by
    simp [rect,cell,inside,Fintype.sum_prod_type,ite_and]
  have atomN : ‖atom d (cell i j)‖ = root d (i,j) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (root_pos hd _).le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    simp [atom,cell,inside,ite_and,ite_pow]
  have h := residual (input A d) (atom d) 0 (cell i j)
  have z : approx (input A d) (atom d) 0 = 0 := by simp [approx,stage]
  have e : Oracle.raw d (input A d) = A := funext fun p => div_mul_cancel₀ _ (root_pos hd p).ne'
  rwa [phi,z,sub_zero,sub_zero,← Oracle.dual,e,test,atomN] at h

theorem not_universal (A : Mat V) {i j : V} (hne : i ≠ j) (edge : A (i,j) = 1)
    {s : ℕ} (hs : 0 < s) (B : ℝ) : ∃ d, (∀ x, 0 < d x) ∧ ¬ Pseudo A d s B := by
  let t := |B| + 1
  have ht : 0 < t := by unfold t; positivity
  let d (x : V) : ℝ := if x = j then t^2 else 1
  have hd (x) : 0 < d x := by unfold d; split <;> positivity
  refine ⟨d,hd,fun h => ?_⟩
  have h1 := (pseudo_mono A h hs).2
  have h2 := singleton_test A hd i j
  rw [edge,abs_one,show root d (i,j) = t by simp [root,d,hne,Real.sqrt_sq ht.le]] at h2
  have md : t^2 ≤ mass d := by
    have q := single_le_sum (f:=d) (fun x _ => (hd x).le) (mem_univ j)
    rwa [show d j = t^2 by simp [d]] at q
  have bad : t ≤ B := by
    apply le_trans _ h1
    apply le_trans _ (mul_le_mul_of_nonneg_right md (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left h2 ht.le]
  exact (show B < t by unfold t; linarith only [le_abs_self B]).not_ge bad

theorem universal_empty (A : Mat V) (h : Pad.Simple A) {s : ℕ} (hs : 0 < s)
    {B : ℝ} (allD : ∀ d, (∀ x, 0 < d x) → Pseudo A d s B) : A = 0 := by
  funext p
  rcases p with ⟨i,j⟩
  rcases h.2.2 (i,j) with e|e
  · exact e
  · have ne : i ≠ j := by intro t; subst j; rw [h.1] at e; exact zero_ne_one e
    obtain ⟨d,hd,hn⟩ := not_universal A ne e hs B
    exact (hn (allD d hd)).elim

end GraphRegularity.Calibrated
