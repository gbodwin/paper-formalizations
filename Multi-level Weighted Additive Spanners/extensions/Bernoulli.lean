import Sampled
namespace MLWAS.Continuous.Original.Draw
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {q : ℝ}

def law (q : ℝ) (T : Finset V) :=
  (∏ _ ∈ T, q) * (∏ _ ∈ (univ \ T), (1-q))

theorem positive (l : 0 ≤ q) (h : q ≤ 1) (T : Finset V) : 0 ≤ law q T :=
  mul_nonneg (prod_nonneg fun _ _ => l) (prod_nonneg fun _ _ => sub_nonneg.mpr h)

theorem miss (q : ℝ) (A : Finset V) :
    (∑ T ∈ (univ : Finset V).powerset, law q T * (if Disjoint T A then 1 else 0)) =
      (1-q)^A.card := by
  let f := fun v => q * (if v ∉ A then 1 else 0)
  have cross : ∀ v, f v + (1-q) = if v ∈ A then 1-q else 1 := by
    intro v; unfold f; split_ifs <;> first | contradiction | ring
  have s := prod_add f (fun _ => 1-q) univ
  simp_rw [cross] at s
  rw [prod_ite_mem univ A (fun _ => 1-q),univ_inter,prod_const] at s
  rw [s]
  refine sum_congr rfl fun T _ => ?_
  have dis : (∀ i ∈ T, i ∉ A) ↔ Disjoint T A := disjoint_left.symm
  unfold f law
  simp only [prod_mul_distrib,prod_boole,dis]
  ring

theorem mass (V : Type) [Fintype V] (q : ℝ) :
    (∑ T ∈ (univ : Finset V).powerset, law q T) = 1 := by
  simpa using miss q (∅ : Finset V)

theorem marginal (q : ℝ) (x : V) :
    (∑ T ∈ (univ : Finset V).powerset, law q T * (if x ∈ T then 1 else 0)) = q := by
  have h := miss q {x}
  have e : (∑ T ∈ (univ : Finset V).powerset, law q T * (if x ∈ T then 1 else 0)) +
      (∑ T ∈ (univ : Finset V).powerset, law q T * (if Disjoint T {x} then 1 else 0)) = 1 := by
    rw [← sum_add_distrib]
    apply Eq.trans _ (mass V q)
    refine sum_congr rfl fun T _ => ?_
    by_cases t : x ∈ T <;> simp [t]
  rw [h,card_singleton,pow_one] at e
  linarith

theorem expected (V : Type) [Fintype V] (q : ℝ) :
    (∑ T ∈ (univ : Finset V).powerset, law q T * T.card) = Fintype.card V*q := by
  have cnt : ∀ T : Finset V, (T.card:ℝ) = ∑ x : V, if x ∈ T then (1:ℝ) else 0 := by
    intro T
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  simp_rw [cnt,mul_sum]
  rw [sum_comm]
  simp_rw [marginal]
  simp

def amp (q : ℝ) := 1 - (1-q)^1024

theorem generic_bounds (l : 0 ≤ q) (h : q ≤ 1) (a : ℕ) :
    0 ≤ 1-(1-q)^a ∧ 1-(1-q)^a ≤ 1 ∧ 1-(1-q)^a ≤ a*q := by
  have b := one_add_mul_le_pow (a:=-q) (by linarith) a
  rw [← sub_eq_add_neg] at b
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self 1 l)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _),by linarith⟩

theorem amp_bounds (l : 0 ≤ q) (h : q ≤ 1) :
    0 ≤ amp q ∧ amp q ≤ 1 ∧ amp q ≤ 1024*q := by
  simpa only [amp,Nat.cast_ofNat] using generic_bounds l h 1024

theorem generic_tail (l : 0 ≤ q) (h : q ≤ 1) (n : ℕ) (sz : 128 ≤ 1+n*q) :
    (1-q)^n ≤ 1/128 := by
  have t := sz.trans (one_add_mul_le_pow (a:=q) (by linarith) n)
  have b : ((1+q)*(1-q))^n ≤ 1 := pow_le_one₀ (mul_nonneg (add_nonneg zero_le_one l) (sub_nonneg.mpr h))
    (show (1+q)*(1-q) ≤ 1 by nlinarith [sq_nonneg q])
  rw [mul_pow] at b
  have u := (mul_le_mul_of_nonneg_right t (pow_nonneg (sub_nonneg.mpr h) _)).trans b
  linarith

theorem tail (l : 0 ≤ q) (h : q ≤ 1) (m : ℕ) (size : 1 ≤ 8*q*m) :
    (1-amp q)^m ≤ 1/128 := by
  unfold amp
  rw [sub_sub_cancel,← pow_mul]
  apply generic_tail l h
  push_cast
  linarith

end
end MLWAS.Continuous.Original.Draw
