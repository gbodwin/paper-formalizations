import BandProjection
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

theorem aggregate {B : Mat (V k)} (b : RowBasis B) (h : ℝ) :
    ∑ j, form (band k t) (test (b j : Vec (Idx k))) * h^2 ≤
      h^4 * total (band k t) + 324*N k^2 * Module.finrank ℝ (space B) := by
  let A := band k t
  let J (p : V k × V k) := test (projRow B p.1 : Vec (Idx k)) p.2
  have e (p : V k × V k) :
      ∑ j, A p * test (b j : Vec (Idx k)) p.1 * test (b j : Vec (Idx k)) p.2 * h^2 =
        A p * J p * h^2 := by
    have eq := row_sum b p.2 (projRow B p.1)
    simp_rw [proj_test] at eq
    unfold J
    rw [← eq,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hx (p : V k × V k) : A p * J p * h^2 ≤ h^4*A p + J p^2 := by
    rcases band01 (t := t) p with g|g <;> unfold A <;> rw [g] <;>
      linarith only [sq_nonneg (h^2-J p),sq_nonneg (J p),sq_nonneg (h^2)]
  change ∑ j, form A (test (b j : Vec (Idx k))) * h^2 ≤ _
  simp only [form,bil,sum_mul]
  rw [sum_comm]
  simp_rw [e]
  apply le_trans (sum_le_sum (s := univ) (fun p _ => hx p))
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (proj_second b)

theorem band_unit {h : ℝ} (hh : 1 ≤ h) (ht : t*h^4 = 1)
    {B : Mat (V k)} (hb : Bounded B (2*N k))
    (hc : Close (band k t) B (5*(t*total (band k t) / 1000)))
    (b : Vec (Idx k)) (hu : ‖b‖ = 1) :
    form B (test b)*h^2 ≤ form (band k t) (test b)*h^2 + 2000*N k^2 := by
  have hn := npos k
  have hp : 0 < h := by linarith
  have ha : Bounded (band k t) (N k) := band_bdd
  let f := test b
  let g := fun x => cap h (f x)
  have b1 : (form B f - form B g)*h^2 ≤ 2*(2*N k)*(324*N k) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      ((form_tail hb hp.le f).trans (mul_le_mul_of_nonneg_left (fourth b hu) (by positivity)))
  have b2 : (-(form (band k t) f - form (band k t) g))*h^2 ≤ 2*N k*(324*N k) :=
    (mul_le_mul_of_nonneg_right (neg_le_abs (form (band k t) f - form (band k t) g))
      (sq_nonneg h) |>.trans ((form_tail ha hp.le f).trans
        (mul_le_mul_of_nonneg_left (fourth b hu) (by positivity))))
  have a := (abs_le.mp (transfer hc g hp (fun i => cap_le hp.le (f i)))).1
  have b3 := mul_le_mul_of_nonneg_right a (sq_nonneg h)
  unfold f at *
  linarith only [b1,b2,b3,congrArg (fun v : ℝ => v*total (band k t)) ht,
    band_upper (k := k) (t := t),sq_nonneg (N k)]

theorem band_trace {h : ℝ} (hh : 1 ≤ h) (ht : t*h^4 = 1)
    {B : Mat (V k)} (hb : Bounded B (2*N k))
    (hc : Close (band k t) B (5*(t*total (band k t) / 1000))) :
    trace B * h^2 ≤ h^4 * total (band k t) + 2324*N k^2 * Module.finrank ℝ (space B) := by
  let b := stdOrthonormalBasis ℝ (space B)
  have e : trace B * h^2 = ∑ j, form B (test (b j : Vec (Idx k))) * h^2 := by
    rw [trace,Fintype.sum_prod_type]
    simp_rw [fun x => row_trace B x b]
    rw [sum_comm,sum_mul]
    simp only [form,bil,Fintype.sum_prod_type]
  rw [e]
  have hx := sum_le_sum (s := univ) fun j _ =>
    band_unit hh ht hb hc (b j : Vec (Idx k)) (b.orthonormal.1 j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
  linarith only [hx,aggregate (t := t) b h]

end GraphRegularity.Cube
