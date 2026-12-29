import Review87.Centers

namespace Spanning.Review87.Centers
open Finset Real
noncomputable section
variable {n : ℕ} {q p : ℝ}

def sample (a : Fin n → Bool) := univ.filter (fun i => a i = true)

def average (d : Fin n → ℝ) (a : Fin n → Bool) :=
  (∑ i ∈ sample a, d i) / (sample a).card

def bad (d : Fin n → ℝ) (p q : ℝ) :=
  ∑ a : Fin n → Bool, if q < average d a then mass p a else 0

theorem excess (d : Fin n → ℝ) (a : Fin n → Bool)
    (hq : 0 ≤ q) (fail : q < average d a) :
    q * (sample a).card < ∑ i ∈ sample a, d i := by
  by_cases h : (sample a).card = 0
  · simp [average,h] at fail
    exact (not_lt.mpr hq fail).elim
  exact (lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h :
    (0:ℝ) < (sample a).card)).mp fail

theorem saturated (d : Fin n → ℝ) (hq : 0 ≤ q) (mean : 5 * ∑ i, d i ≤ n*q) :
    bad d 1 q = 0 := by
  apply sum_eq_zero
  intro a _
  split
  · rename_i h
    have f := excess d a hq h
    by_cases all : ∀ i, a i = true
    · have e : sample a = univ := by ext i; simp [sample,all]
      rw [e,card_univ,Fintype.card_fin] at f
      nlinarith [mul_nonneg (Nat.cast_nonneg n) hq]
    · push Not at all
      obtain ⟨i,hi⟩ := all
      exact prod_eq_zero (mem_univ i) (by simp [bit,hi])
  · rfl

theorem wide (d : Fin n → ℝ) (hd : ∀ i, d i ≤ n) (large : (n:ℝ) ≤ q) :
    bad d p q = 0 := by
  apply sum_eq_zero
  intro a _
  split
  · rename_i h
    exfalso
    exact (by
      have f := excess d a ((Nat.cast_nonneg n).trans large) h
      have z := sum_le_sum (s:=sample a) (fun i _ => (hd i).trans large)
      rw [sum_const,nsmul_eq_mul,mul_comm] at z
      exact (not_lt.mpr z) f)
  · rfl

theorem positive_shift (hn : 0 < (n:ℝ)) (d : Fin n → ℝ) (a : Fin n → Bool)
    (hq : 0 ≤ q) (fail : q < average d a) :
    0 ≤ shift (fun i => d i/n) (q/n) a := by
  have e := excess d a hq fail
  unfold shift
  rw [← sum_filter]
  change 0 ≤ ∑ i ∈ sample a, (d i/n - q/n)
  simp only [div_eq_mul_inv,← sub_mul,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact mul_nonneg (sub_nonneg.mpr (by linarith)) (inv_nonneg.mpr hn.le)

theorem average_tail (hn : 0 < (n:ℝ)) (d : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ n) (hq : 0 ≤ q)
    (mean : 5 * ∑ i, d i ≤ n*q) (hp : 0 ≤ p) :
    bad d (min 1 p) q ≤ exp (-(p*q)/2) := by
  rcases le_total 1 p with u|u
  · rw [min_eq_left u,saturated d hq mean]
    exact exp_nonneg _
  rw [min_eq_right u]
  rcases le_total (n:ℝ) q with b|b
  · rw [wide d hd b]
    exact exp_nonneg _
  let x := fun i => d i/n
  have z : 5 * ∑ i, x i ≤ n*(q/n) := by
    simp only [x,div_eq_mul_inv,← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right mean (inv_nonneg.mpr hn.le)
  have t := exponential_bound x (fun i => div_nonneg (hl i) hn.le)
    (fun i => (div_le_one hn).mpr (hd i)) (div_nonneg hq hn.le)
    ((div_le_one hn).mpr b) z hp u
  rw [show p*n*(q/n)=p*q by field_simp] at t
  apply le_trans _ t
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    exact le_mul_of_one_le_right (prob hp u a) (Real.one_le_exp (positive_shift hn d a hq h))
  · exact mul_nonneg (prob hp u a) (exp_nonneg _)

/-- p. 19 with q=max(5D,ℓ)=ρD for D>0. Writing the answer as
exp(-(c*q/(2ℓ))*log n) also handles D=0, without dividing by D. -/
theorem page19 (hn : 1 ≤ (n:ℝ)) (d : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ n) (D c ℓ : ℝ)
    (mean : ∑ i, d i = n*D) (hc : 0 ≤ c) (hp : 0 < ℓ) :
    let q := max (5*D) ℓ
    bad d (min 1 (c*log n/ℓ)) q ≤ exp (-(c*q/(2*ℓ))*log n) := by
  intro q
  have hq : ℓ ≤ q := le_max_right _ _
  have z : 5 * ∑ i, d i ≤ n*q := by
    rw [mean,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  apply (average_tail (zero_lt_one.trans_le hn) d hl hd (hp.le.trans hq) z
    (div_nonneg (mul_nonneg hc (log_nonneg hn)) hp.le)).trans
  exact le_of_eq (congrArg exp (by ring))

end
end Spanning.Review87.Centers
