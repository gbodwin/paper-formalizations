import DynamicSpanners.Bernoulli

namespace DynamicSpanners.Bernoulli
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def rate (x q : ℝ) := min (x / q) 1

theorem miss_le {A U : Finset V} {x q : ℝ} (x0 : 0 ≤ x) (q0 : 0 < q)
    (h : q ≤ U.card) (sub : U ⊆ A) :
    prob (rate x q) A (fun S => Disjoint U S) ≤ exp (-x) := by
  rw [miss_exact _ sub,rate]
  rcases le_total (x/q) 1 with small | large
  · rw [min_eq_left small]
    have bound : 1 - x/q ≤ exp (-(x/q)) := by linarith [add_one_le_exp (-(x/q))]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr small) bound U.card).trans
    rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
    calc
      x = q*(x/q) := (mul_div_cancel₀ x q0.ne').symm.trans (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right h (div_nonneg x0 q0.le)
  · have u : U.card ≠ 0 := by intro e; rw [e,Nat.cast_zero] at h; linarith
    rw [min_eq_right large,sub_self,zero_pow u]
    exact (exp_pos _).le

theorem tail {A : Finset V} {p t : ℝ} (hp : 0 ≤ p) (one : p ≤ 1) (pt : p ≤ t) :
    prob p A (fun S => 3 * t * A.card < (S.card : ℝ)) ≤ exp (-(t * A.card)) := by
  let y := 3*t*A.card
  let f := fun S : Finset V => y < (S.card : ℝ)
  have a : p*exp 1 + (1-p) ≤ exp (2*t) := by
    have l := mul_le_mul_of_nonneg_left exp_one_lt_three.le hp
    linarith [add_one_le_exp (2*t)]
  have b : 0 ≤ p*exp 1 + (1-p) :=
    add_nonneg (mul_nonneg hp (exp_pos _).le) (sub_nonneg.mpr one)
  apply le_of_mul_le_mul_right _ (exp_pos y)
  rw [prob_eq p A f, sum_mul]
  calc
    _ ≤ ∑ S ∈ A.powerset.filter f, mass p A S * (exp 1)^S.card := by
      apply sum_le_sum
      intro S hs
      have m : y < (S.card : ℝ) := (mem_filter.mp hs).2
      apply mul_le_mul_of_nonneg_left _ (nonneg hp one A S)
      rw [← exp_nat_mul,mul_one,exp_le_exp]; exact m.le
    _ ≤ ∑ S ∈ A.powerset, mass p A S * (exp 1)^S.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
        mul_nonneg (nonneg hp one A S) (pow_nonneg (exp_pos _).le _)
    _ = (p*exp 1+(1-p))^A.card := polynomial ..
    _ ≤ (exp (2*t))^A.card := pow_le_pow_left₀ b a _
    _ = exp (-(t*A.card))*exp y := by
      rw [← exp_nat_mul,← exp_add]
      congr 1
      unfold y
      ring

theorem scale_error {a r n : ℝ} (ha : 1 ≤ a) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    r * exp (-(a * log (r*n) + 1)) + exp (-(a * log (r*n) + 1)) ≤ 1 / n^a := by
  have rp : 0 < r := by linarith
  have np : 0 < n := by linarith
  rw [exp_neg, rpow_def_of_pos np]
  let z := a*log (r*n)+1
  have h : (r+1)*exp (log n*a) ≤ exp z := by
    calc
      _ ≤ (r*exp 1)*exp (log n*a) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith [mul_le_mul_of_nonneg_left exp_one_gt_two.le rp.le]
      _ = exp (log r+1+log n*a) := by rw [exp_add,exp_add,exp_log rp]
      _ ≤ exp z := by
        rw [exp_le_exp]
        unfold z
        rw [log_mul rp.ne' np.ne']
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (log_nonneg hr)]
  change r*(exp z)⁻¹ + (exp z)⁻¹ ≤ _
  rw [← add_one_mul,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mpr (by rw [one_mul]; exact h)

def Bad {I : Type*} (A : Finset V) (U : I → Finset V) (idx : Finset I)
    (x q : ℝ) (S : Finset V) :=
  (∃ i ∈ idx, Disjoint (U i) S) ∨ 3*x*A.card/q < (S.card : ℝ)

/-- Lemma 2.3 for any nonempty finite family, positive real threshold, real exponent.
Failure is either a missed set or a sample strictly above the paper's size bound. -/
theorem lemma23 {I : Type*} (A : Finset V) (U : I → Finset V) (idx : Finset I)
    (many : idx.Nonempty) {q a : ℝ} (q0 : 0 < q) (ha : 1 ≤ a)
    (ok : ∀ i ∈ idx, U i ⊆ A ∧ q ≤ (U i).card) :
    let x := a * log ((idx.card : ℝ) * A.card) + 1
    prob (rate x q) A (Bad A U idx x q) ≤ 1 / (A.card : ℝ)^a := by
  intro x
  obtain ⟨i,mi⟩ := many
  have r : (1:ℝ) ≤ idx.card := by exact_mod_cast card_pos.mpr (show idx.Nonempty from ⟨i,mi⟩)
  have n0 : 0 < (A.card : ℝ) :=
    (q0.trans_le (ok i mi).2).trans_le (by exact_mod_cast card_le_card (ok i mi).1)
  have n : (1:ℝ) ≤ A.card := by
    have : 0 < A.card := by exact_mod_cast n0
    exact_mod_cast this
  have x0 : 0 ≤ x := by
    have w := log_nonneg (one_le_mul_of_one_le_of_one_le r n)
    unfold x
    exact add_nonneg (mul_nonneg (by linarith) w) zero_le_one
  have t0 := div_nonneg x0 q0.le
  have p0 : 0 ≤ rate x q := le_min t0 zero_le_one
  have p1 : rate x q ≤ 1 := min_le_right _ _
  have m := union_many p0 p1 A (fun j S => Disjoint (U j) S) idx
    (fun j h => miss_le x0 q0 (ok j h).2 (ok j h).1)
  have t := tail (A := A) p0 p1 (min_le_left (x/q) 1)
  have b : exp (-(x/q*A.card)) ≤ exp (-x) := by
    rw [exp_le_exp,neg_le_neg_iff]
    have qn := (ok i mi).2.trans (show ((U i).card : ℝ) ≤ A.card by exact_mod_cast card_le_card (ok i mi).1)
    exact (div_mul_cancel₀ x q0.ne').symm.le.trans (mul_le_mul_of_nonneg_left qn t0)
  unfold Bad
  rw [show 3*x*(A.card : ℝ)/q = 3*(x/q)*A.card by ring]
  exact (union p0 p1 _ _ _).trans ((add_le_add m (t.trans b)).trans (scale_error ha r n))

end
end DynamicSpanners.Bernoulli
