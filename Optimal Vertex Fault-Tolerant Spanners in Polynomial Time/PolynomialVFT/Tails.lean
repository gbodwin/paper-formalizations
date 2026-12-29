import PolynomialVFT.Sampling
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {A : Type} [Fintype A] {a : ℕ}

def trials (P : A → Prop) (x : Fin a → A) := count fun i => P (x i)

omit [Fintype A] in
theorem trials_flip (P : A → Prop) (x : Fin a → A) :
    trials P x + trials (fun y => ¬P y) x = a := by
  simpa [trials] using count_not (fun i => P (x i))

theorem mgf (P : A → Prop) (n : ℕ) :
    (∑ x : Fin n → A, 2^trials P x) = (Fintype.card A + count P)^n := by
  let g := fun (_ : Fin n) (x : A) => 1 + (if P x then 1 else 0 : ℕ)
  have hi (x : Fin n → A) : 2^trials P x = ∏ i, g i (x i) := by
    have he : ∀ i, g i (x i) = if P (x i) then 2 else 1 := by
      intro i
      unfold g
      split <;> rfl
    simp_rw [he]
    rw [prod_ite]
    simp [trials,count]
  simp_rw [hi]
  rw [← Fintype.prod_sum g]
  simp [g,sum_add_distrib,count]

theorem mgf_tail (P : A → Prop) (n b : ℕ) :
    2^b * count (fun x : Fin n → A => b ≤ trials P x) ≤ (Fintype.card A + count P)^n := by
  rw [← mgf,count_def,card_filter,mul_sum]
  apply sum_le_sum
  intro x _
  split
  · rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) ‹_›
  · simp

theorem upper_eighth (P : A → Prop) (n : ℕ) (h : 8*count P ≤ Fintype.card A) :
    2^n * count (fun x : Fin (16*n) → A => 16*n ≤ 4*trials P x) ≤
      Fintype.card (Fin (16*n) → A) := by
  let N := Fintype.card A
  have h0 : 2^n * (N + count P)^(16*n) ≤ 2^(4*n) * N^(16*n) := by
    have he : 8*(N + count P) ≤ 9*N := by unfold N; omega
    have hb : 2*(N + count P)^16 ≤ 2^4 * N^16 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^16 by decide)
      have hh := Nat.pow_le_pow_left he 16
      rw [mul_pow,mul_pow] at hh
      nlinarith only [hh,Nat.zero_le (N^16)]
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left hb n
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(4*n) by positivity)
  have he := count_congr (P := fun x : Fin (16*n) → A => 16*n ≤ 4*trials P x)
    (Q := fun x => 4*n ≤ trials P x) (fun _ => by omega)
  rw [he,mul_left_comm]
  exact (Nat.mul_le_mul_left _ (mgf_tail P (16*n) (4*n))).trans h0

theorem lower_half (P : A → Prop) (n : ℕ) (h : Fintype.card A ≤ 2*count P) :
    2^n * count (fun x : Fin (16*n) → A => 4*trials P x < 16*n) ≤
      Fintype.card (Fin (16*n) → A) := by
  let N := Fintype.card A
  let Q := fun x => ¬P x
  have h0 : 2^n * (N + count Q)^(16*n) ≤ 2^(12*n) * N^(16*n) := by
    have he : 2*(N + count Q) ≤ 3*N := by
      have ht := count_not P
      unfold N Q
      omega
    have hb : 2*(N + count Q)^16 ≤ 2^12 * N^16 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^16 by decide)
      have hh := Nat.pow_le_pow_left he 16
      rw [mul_pow,mul_pow] at hh
      nlinarith only [hh,Nat.zero_le (N^16)]
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left hb n
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(12*n) by positivity)
  rw [mul_left_comm]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    ((Nat.mul_le_mul_left _ (mgf_tail Q (16*n) (12*n))).trans h0)
  apply count_mono
  intro x hx
  have hh : trials P x + trials Q x = 16*n := trials_flip _ _
  omega

end PolynomialVFT
