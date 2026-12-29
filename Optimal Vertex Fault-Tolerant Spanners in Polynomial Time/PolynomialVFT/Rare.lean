import PolynomialVFT.Adaptive
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

/-- Two finite Bernoulli inequalities. -/
theorem bern_lower (x y n : ℕ) :
    (x+n*y)*x^n ≤ x*(x+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (x+y) ih,Nat.zero_le (n*y*y*x^n)]

theorem bern_upper (x y n : ℕ) :
    x*(x+y)^n ≤ x*x^n + n*y*(x+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right x ih,Nat.zero_le ((n+1)*y*y*(x+y)^n),
      Nat.zero_le (y*x*(x+y)^n)]

variable {A : Type} [Fintype A] [Nonempty A]

theorem rare_upper (P : A → Prop) (n b : ℕ) (h : 2*n*count P ≤ Fintype.card A) :
    2^b * count (fun x : Fin (n*b) → A => 2*b ≤ trials P x) ≤
      Fintype.card (Fin (n*b) → A) := by
  let N := Fintype.card A
  have hn : 0 < N := Fintype.card_pos
  have hb : (N+count P)^n ≤ 2*N^n := by
    apply Nat.le_of_mul_le_mul_left _ hn
    change 2*n*count P ≤ N at h
    nlinarith only [bern_upper N (count P) n,Nat.mul_le_mul_right ((N+count P)^n) h]
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b by positivity)
  rw [← mul_assoc,← pow_add,← two_mul]
  apply le_trans (mgf_tail P _ _)
  rw [pow_mul (Fintype.card A + _),pow_mul (Fintype.card A),← mul_pow]
  exact Nat.pow_le_pow_left hb _

theorem rare_lower (P : A → Prop) (D b : ℕ) (hd : 1 ≤ D)
    (h : Fintype.card A ≤ D*count P) :
    2^b * count (fun x : Fin (4*D*b) → A => trials P x < b) ≤
      Fintype.card (Fin (4*D*b) → A) := by
  let N := Fintype.card A
  let Q := fun x => ¬P x
  let M := N + count Q
  have hm : M + count P = 2*N := by
    have hh := count_not P
    unfold M N Q
    omega
  have hN : 0 < N := Fintype.card_pos
  have hM : 0 < M := by unfold M; omega
  have hx : 2*M^(2*D) ≤ (2*N)^(2*D) := by
    have hh := bern_lower M (count P) (2*D)
    rw [hm] at hh
    apply Nat.le_of_mul_le_mul_left _ hM
    apply le_trans _ hh
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    change N ≤ D*count P at h
    nlinarith
  let n := 4*D*b
  have hlen : 2*b ≤ n := by unfold n; nlinarith
  have hh : 2^(2*b)*M^n ≤ (2*N)^n := by
    rw [show n = 2*D*(2*b) by unfold n; ring,pow_mul M,pow_mul (2*N),← mul_pow]
    exact Nat.pow_le_pow_left hx _
  have htail : 2^(n-b) * count (fun x : Fin n → A => trials P x < b) ≤ M^n := by
    refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (mgf_tail Q n (n-b))
    intro x hx'
    have hq : trials P x + trials Q x = n := trials_flip _ _
    omega
  rw [Fintype.card_fun,Fintype.card_fin]
  change 2^b * count (fun x : Fin n → A => trials P x < b) ≤ N^n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  rw [← mul_pow,← mul_assoc,← pow_add,show n+b = 2*b+(n-b) by omega,pow_add,mul_assoc]
  exact (Nat.mul_le_mul_left _ htail).trans hh
end PolynomialVFT
