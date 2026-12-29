import GraphRegularity.Prune
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube
variable {k : ℕ}

def cap (h x : ℝ) := if |x| ≤ h then x else 0

theorem cap_le {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : |cap h x| ≤ h := by
  unfold cap
  split
  · assumption
  · simpa using hh

theorem cap_err {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    |x*y - cap h x * cap h y| * h^2 ≤ x^4 + y^4 := by
  have aux (a b : ℝ) (ha : h ≤ |a|) (hb : |b| ≤ |a|) :
      |a*b| *h^2 ≤ a^4 + b^4 := by
    rw [abs_mul]
    calc
      _ ≤ |a| *|a| *|a|^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          (pow_le_pow_left₀ hh ha 2) (by positivity) (by positivity)
      _ = a^4 := by rw [← sq,sq_abs]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  unfold cap
  by_cases hx : |x| ≤ h
  · by_cases hy : |y| ≤ h
    · simp [hx,hy]; positivity
    simpa [hx,hy,mul_comm,add_comm] using aux y x (le_of_not_ge hy) (hx.trans (le_of_not_ge hy))
  simp only [hx,ite_false,zero_mul,sub_zero]
  rcases le_total |y| |x| with h1|h1
  · exact aux x y (le_of_not_ge hx) h1
  simpa [mul_comm,add_comm] using aux y x ((le_of_not_ge hx).trans h1) h1

theorem form_tail {B : Mat (V k)} {u h : ℝ} (hb : Bounded B u) (hh : 0 ≤ h)
    (f : V k → ℝ) :
    |form B f - form B (fun x => cap h (f x))| * h^2 ≤ 2*u*∑ x, (f x)^4 := by
  let D : Mat (V k) := fun p => B p * (f p.1)^4
  have hD : total D ≤ u * ∑ x, (f x)^4 := by
    rw [total,Fintype.sum_prod_type,mul_sum]
    apply sum_le_sum
    intro x _
    simp only [D,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb.2.2 _) (by positivity)
  rw [form,form,bil,bil,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ p : V k × V k, (D p + D p.swap) := by
      apply sum_le_sum
      intro p _
      rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (hb.1 p),mul_assoc]
      simp only [D,hb.2.1,Prod.fst_swap,← mul_add]
      exact mul_le_mul_of_nonneg_left (cap_err hh _ _) (hb.1 p)
    _ ≤ _ := by
      rw [sum_add_distrib,swap_total]
      change total D + total D ≤ _
      linarith only [hD]

theorem noise_form (t : ℝ) (b : Vec (Idx k)) (hb : ‖b‖ = 1) :
    form (noise k t) (test b) ≤ 18 * N k ^ 2 * t^2 := by
  let f := test b
  have hn := npos k
  have hf : ∑ x, (f x)^2 ≤ 18*N k := by
    have h0 : ∑ x, 36*(f x)^2 ≤ ∑ x, ((f x)^4+324) :=
      sum_le_sum fun x _ => by nlinarith [sq_nonneg ((f x)^2-18)]
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h0
    change 36*(∑ x, (f x)^2) ≤ (∑ x, (f x)^4) + N k*324 at h0
    have h4 : ∑ x, (f x)^4 ≤ 324 * N k := fourth b hb
    linarith only [h0,h4]
  have eq : form (noise k t) f = N k * t^2 * ∑ x, (f x)^2 := by
    rw [form,bil,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [f,mul_right_comm _ (test b x),← sum_mul,noise_test]
    ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ N k * t^2 by positivity)).trans_eq (by ring)

theorem unit_bound {t h : ℝ} (hh : 1 ≤ h) (ht : t*h^4 = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {B : Mat (V k)} (hb : Bounded B (2*N k))
    (hc : Close (noise k t) B (5*(t*N k^2 / 1000)))
    (b : Vec (Idx k)) (hu : ‖b‖ = 1) : form B (test b)*h^2 ≤ 2000*N k^2 := by
  have hn := npos k
  have hp : 0 < h := by linarith
  have ha : Bounded (noise k t) (N k) :=
    ⟨noise_nn ht0 ht1,fun p => (graph k t ht0 ht1).symm p,fun i => (noise_deg t i).le⟩
  let f := test b
  let g := fun x => cap h (f x)
  have b1 : (form B f - form B g)*h^2 ≤ 2*(2*N k)*(324*N k) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      ((form_tail hb hp.le f).trans (mul_le_mul_of_nonneg_left (fourth b hu) (by positivity)))
  have b2 : (-(form (noise k t) f - form (noise k t) g))*h^2 ≤ 2*N k*(324*N k) :=
    (mul_le_mul_of_nonneg_right (neg_le_abs (form (noise k t) f - form (noise k t) g))
      (sq_nonneg h) |>.trans ((form_tail ha hp.le f).trans
        (mul_le_mul_of_nonneg_left (fourth b hu) (by positivity))))
  have a := (abs_le.mp (transfer hc g hp (fun i => cap_le hp.le (f i)))).1
  have b3 := mul_le_mul_of_nonneg_right a (sq_nonneg h)
  have b4 := mul_le_mul_of_nonneg_right (noise_form t b hu) (sq_nonneg h)
  have h0 : t^2*h^2 ≤ 1 := by
    calc
      _ ≤ t*h^4 := mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg (h^2-1)])
          (by positivity) ht0
      _ = _ := ht
  have ht' := congrArg (fun v => v*N k^2) ht
  unfold f at *
  linarith only [b1,b2,b3,b4,ht',mul_le_mul_of_nonneg_right h0 (sq_nonneg (N k)),sq_nonneg (N k)]

end GraphRegularity.Cube
