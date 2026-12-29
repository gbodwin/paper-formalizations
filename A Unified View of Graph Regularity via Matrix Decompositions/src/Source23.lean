import Direct23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U : Type} [Fintype I] [Fintype U]

theorem weighted_total (d : U → ℝ) (hd : ∀ x, 0 < d x) (X : U × U → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (he : (∑ x, d x)^2 * energy d d X ≤ B^2) :
    (∑ x, ∑ y, d x * d y * |X (x,y)|) ≤ B := by
  let g (p : U × U) := √(d p.1 * d p.2)
  have e (p : U × U) : g p ^ 2 = d p.1 * d p.2 := sq_sqrt
    (mul_nonneg (hd _).le (hd _).le)
  have a : ∑ p, g p ^ 2 = (∑ x, d x)^2 := by
    simp only [e,Fintype.sum_prod_type,← mul_sum,← sum_mul,pow_two]
  have b : ∑ p, (g p * |X p|)^2 = energy d d X := by
    simp only [mul_pow,e,sq_abs,Fintype.sum_prod_type,energy,mul_sum,mul_assoc]
  have h := sum_mul_sq_le_sq_mul_sq univ g (fun p => g p * |X p|)
  rw [a,b] at h
  have hh := h.trans he
  simpa only [Fintype.sum_prod_type,← mul_assoc,← pow_two,e] using le_of_sq_le_sq hh hb

theorem source_direct (A : I → Box U U) (h : Laminar (signatures A))
    {d : U → ℝ} (hd : ∀ x, 0 < d x) {B : ℝ} (hb : 0 ≤ B)
    (he : (∑ x, d x)^2 * energy d d (value A) ≤ B^2) :
    ∃ (J : Type) (_ : Fintype J) (F : J → Box U U),
      Fintype.card J ≤ 4 * Fintype.card I ∧ value F = value A ∧
      (∀ p, (active F p).card ≤ 1) ∧
      (∑ j, vol d d (F j)) ≤ B ∧
      ∀ j, |(F j).c| * (∑ x, if (F j).row x then d x else 0) *
        (∑ y, if (F j).col y then d y else 0) ≤ B := by
  obtain ⟨J,inst,F,hc,hv,hf,ha⟩ := direct_result A h
  have ht := (ha d d).trans_le (weighted_total d hd (value A) hb he)
  refine ⟨J,inst,F,hc,hv,hf,ht,?_⟩
  intro j
  rw [← factored]
  exact le_trans (single_le_sum (f := fun i => vol d d (F i))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hd _).le (hd _).le) (abs_nonneg _)) (mem_univ j)) ht
end Wrap
