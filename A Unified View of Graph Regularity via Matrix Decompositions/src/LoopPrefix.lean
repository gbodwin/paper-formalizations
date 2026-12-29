import Schemes
import Edges20
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Loops
open Calibrated
variable {V : Type} [Fintype V] {A : Mat V}

def Binary (A : Mat V) := (∀ p, A p.swap = A p) ∧ (∀ p, A p = 0 ∨ A p = 1)
def loops (A : Mat V) := ∑ i, A (i,i)
def off (A : Mat V) : Mat V := fun p => if p.1=p.2 then 0 else A p

omit [Fintype V] in
theorem Binary.nn (h : Binary A) (p) : 0 ≤ A p := by rcases h.2 p with e|e <;> simp [e]

omit [Fintype V] in
theorem Binary.offnn (h : Binary A) (p) : 0 ≤ off A p := by unfold off; split; exact le_rfl; exact h.nn _

theorem total_split (A : Mat V) : total A = total (off A) + loops A := by
  have he (p : V × V) : A p = off A p + if p.1 = p.2 then A (p.1,p.1) else 0 := by
    rcases p with ⟨i,j⟩; by_cases h : i = j <;> simp [off,h]
  rw [total,sum_congr rfl (fun p _ => he p),sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp [loops]

theorem weight_split (A : Mat V) : Calibrated.weight A = m (off A) + loops A := by
  change (total A + loops A)/2 = total (off A)/2 + loops A
  rw [total_split]; ring

theorem same (A : Mat V) (S : Finset V) : Dynamic.score (off A) S = Dynamic.score A S := by
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases e : i = j
  · simp [inside,Dynamic.cutOf,e]
  · simp [off,e]

theorem diag_test {d : V → ℝ} (hd : ∀ v, 0 < d v) (k : ℕ) (i : V) :
    let X := input A d
    let a := atom d
    |A (i,i) - d i * approx X a k (i,i)| ≤ phi X a k * d i := by
  intro X a
  have h := residual X a k (Calibrated.cell i i)
  have n : ‖a (Calibrated.cell i i)‖ = d i := by
    refine (sq_eq_sq₀ (norm_nonneg _) (hd _).le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    simp [a,atom,Calibrated.cell,inside,ite_and,ite_pow,root_sq hd]
    ring
  have e : ⟪X - approx X a k,a (Calibrated.cell i i)⟫ = A (i,i) - d i * approx X a k (i,i) := by
    rw [← Oracle.dual,Oracle.from_input A hd]
    have z : root d (i,i) = d i := by simp [root,← sq,Real.sqrt_sq (hd i).le]
    simp [rect,inside,Calibrated.cell,ite_and,Fintype.sum_prod_type,Oracle.raw,z,mul_comm]
  rwa [e,n] at h

theorem scalar {l D d f x b : ℝ} (hl : 0 < l) (hD : 0 < D) (hd : 0 < d)
    (hf : 4*D*f ≤ l) (hb : b = 0 ∨ b = 1) (hr : |b-d*x| ≤ f*d) :
    b*l^2 ≤ l^3/(2*D)*d + 16*D^2*x^2 := by
  rcases hb with rfl|rfl
  · rw [zero_mul]; positivity
  rw [one_mul]
  by_cases h : 2*D ≤ l*d
  · apply le_add_of_le_of_nonneg _ (by positivity)
    field_simp
    linarith only [h]
  · have bound : l ≤ 4*D*x := by
      have v := mul_le_mul_of_nonneg_right hf hd.le
      have g := (abs_le.mp hr).2
      apply le_of_mul_le_mul_left _ hd
      linarith only [v,mul_le_mul_of_nonneg_left g hD.le,h]
    apply le_add_of_nonneg_of_le (by positivity)
    linarith only [pow_le_pow_left₀ hl.le bound 2]

theorem loop_bound [Nonempty V] {C : ℝ} {s : ℕ} (bin : Binary A)
    (hc : 0 ≤ C) (hs : 0 < s) (room : 8*C ≤ Real.sqrt s)
    (heavy : m A < loops A) (pr : ∃ d, Pseudo A d s (C * m A)) :
    m A < 32*C^2 := by
  obtain ⟨d,h⟩ := pr
  let D := mass d
  let l := m A
  let X := input A d
  let a := atom d
  have hl : 0 < l := by
    have u : loops A ≤ total A := by
      rw [total_split]; exact le_add_of_nonneg_left (sum_nonneg fun _ _ => bin.offnn _)
    unfold l m
    unfold m at heavy
    linarith
  have hD : 0 < D := Learn.positive_mass h.1
  obtain ⟨k,hk,step⟩ := small_step X a s hs
  let y := approx X a k
  have hw : C*m A ≤ C*l := le_rfl
  have hf : 4*D*phi X a k ≤ l := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (s:ℝ) by positivity)
    have j : D*‖approx X a s‖ ≤ C*l := h.2.trans hw
    have cl := mul_nonneg hc hl.le
    linarith only [j,cl,mul_le_mul_of_nonneg_left step hD.le,mul_le_mul_of_nonneg_left room hl.le]
  have sum := sum_le_sum (s := univ) fun i _ =>
    scalar hl hD (h.1 i) hf (bin.2 (i,i)) (diag_test (A := A) h.1 k i)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at sum
  have ys : (∑ i, y (i,i)^2) ≤ ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => y (i,j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  have norm : D * ‖y‖ ≤ C*l := (pseudo_mono A h hk.le).2.trans hw
  change loops A*l^2 ≤ l^3/(2*D)*D + 16*D^2*(∑ i, y (i,i)^2) at sum
  rw [show l^3/(2*D)*D = l^3/2 by field_simp] at sum
  change l < _
  apply lt_of_mul_lt_mul_right _ (pow_pos hl 2).le
  linarith only [mul_lt_mul_of_pos_right (show l < loops A from heavy) (pow_pos hl 2),sum,mul_le_mul_of_nonneg_left ys (sq_nonneg D),
    pow_le_pow_left₀ (mul_nonneg hD.le (norm_nonneg _)) norm 2]

end GraphRegularity.Loops
