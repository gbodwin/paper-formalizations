import Regret18

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
open Oracle
variable {V : Type} [Fintype V]

theorem positive_mass [Nonempty V] {d : V → ℝ} (hd : ∀ i, 0 < d i) : 0 < mass d :=
  sum_pos (fun i _ => hd i) univ_nonempty

def mu (A : Mat V) := normed (degree A)
theorem mu_prob {A : Mat V} (ha : ∀ p, 0 ≤ A p) (ht : 0 < total A) : Prob (mu A) :=
  norm_prob (fun i => sum_nonneg fun j _ => ha (i,j)) ((mass_degree A).symm ▸ ht)

def discard (p μ : V → ℝ) (L : ℝ) (i : V) := L * μ i < p i

def mask (p μ : V → ℝ) (L : ℝ) (Y : Mat V) : Mat V :=
  fun e => if discard p μ L e.1 then 0 else Y e

theorem cost {A : Mat V} (ha : ∀ e, 0 ≤ A e) (ht : 0 < total A)
    {p : V → ℝ} (hp : Prob p) {L : ℝ} (hl : 0 < L) (C : Cut V) :
    |rect (A - mask p (mu A) L A) C| ≤ total A / L := by
  unfold rect
  rw [Fintype.sum_prod_type]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i, total A / L * p i)
  · apply sum_le_sum
    intro i _
    by_cases h : discard p (mu A) L i
    · have hi : degree A i ≤ total A / L * p i := by
        unfold discard mu normed at h
        rw [mass_degree] at h
        field_simp at h ⊢
        linarith only [h]
      apply le_trans _ hi
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      simp only [Pi.sub_apply,mask,h,ite_true,sub_zero]
      split
      · exact (abs_of_nonneg (ha _)).le
      · simpa using ha (i,j)
    · simp [mask,h,mul_nonneg (div_nonneg ht.le hl.le) (hp.1 i)]
  · rw [← mul_sum,show ∑ i, p i = 1 from hp.2,mul_one]

theorem masked (p μ : V → ℝ) (L : ℝ) (A Y : Mat V) (C : Cut V) :
    rect (mask p μ L A - mask p μ L Y) C =
    rect (A-Y) (fun i => if discard p μ L i then false else C.1 i,C.2) := by
  apply sum_congr rfl
  intro e _
  by_cases h : discard p μ L e.1 <;> simp [mask,h,inside]

def value (Y F : Mat V) := ∑ e, 2 * Y e * F e
def col (μ : V → ℝ) (F : Mat V) (j : V) := ∑ i, μ i * (F (i,j))^2
theorem express (p μ : V → ℝ) (F : Mat V) :
    ev p (col μ F) = ∑ e : V × V, μ e.1 * p e.2 * F e^2 := by
  simp only [ev,col,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem single {y f u v r M L : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hr : r^2 ≤ L * M^2 * u * v) :
    2 * (y*r) * f ≤ L * M^2 * y^2 + u*v*f^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < L * M^2 by positivity)
  linarith only [sq_nonneg (L * M^2 * y - r * f), mul_le_mul_of_nonneg_right hr (sq_nonneg f)]

theorem control {d μ : V → ℝ} (hd : ∀ i, 0 < d i) (hm : 0 < mass d)
    (hu : Prob μ) {L : ℝ} (hl : 0 < L) (Y : Vec (V × V)) (F : Mat V) :
    value (mask (normed d) μ L (raw d Y)) F ≤
    L * (mass d * ‖Y‖)^2 + ev (normed d) (col μ F) := by
  rw [express,mul_pow,EuclideanSpace.real_norm_sq_eq,← mul_assoc,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  change 2 * (if discard (normed d) μ L e.1 then 0 else Y e * root d e) * F e ≤
    L * mass d ^ 2 * Y e ^ 2 + μ e.1 * normed d e.2 * F e ^ 2
  split
  next h =>
    have h1 := hu.1 e.1
    have h2 : 0 ≤ normed d e.2 := div_nonneg (hd _).le hm.le
    rw [mul_zero,zero_mul]
    positivity
  next h =>
    apply single hm hl
    rw [root_sq hd]
    have le : d e.1 / mass d ≤ L * μ e.1 := le_of_not_gt h
    unfold normed
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp le) (hd e.2).le]

theorem witness [Nonempty V] {A : Mat V} (ha : ∀ e, 0 ≤ A e) (ht : 0 < total A)
    {d : V → ℝ} {s : ℕ} {B τ L : ℝ} (hs : 0 < s) (hp : Pseudo A d s B)
    (enough : B ≤ Real.sqrt s * (τ/2)) (hl : 0 < L) (budget : total A / L ≤ τ/2) :
    ∃ Y : Mat V, (∀ C, |rect (A-Y) C| ≤ τ) ∧
      ∀ F, value Y F ≤ L * B^2 + ev (normed d) (col (mu A) F) := by
  obtain ⟨i,hi,he⟩ := lemma10 A hs hp
  let W := approx (input A d) (atom d) i
  have hm := positive_mass hp.1
  have hn : mass d * ‖W‖ ≤ B := (pseudo_mono A hp hi.le).2
  have close (C) : |rect (A - raw d W) C| ≤ τ/2 := by
    rw [restore hp.1]
    have h := (he C).trans enough
    rw [mul_comm (Real.sqrt s)] at h
    exact le_of_mul_le_mul_right h (by positivity)
  refine ⟨mask (normed d) (mu A) L (raw d W),fun C => ?_,fun F => ?_⟩
  · have e := (cost ha ht (norm_prob (fun i => (hp.1 i).le) hm) hl C).trans budget
    have k : |rect (mask (normed d) (mu A) L A - mask (normed d) (mu A) L (raw d W)) C| ≤ τ/2 := by
      rw [masked]
      exact close _
    rw [rect_sub] at e k ⊢
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp k).1],
      by linarith only [(abs_le.mp e).2,(abs_le.mp k).2]⟩
  · exact (control hp.1 hm (mu_prob ha ht) hl W F).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) hn 2) hl.le) _)

end GraphRegularity.Learn
