import GraphRegularity.PairTrace
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube
variable {k m : ℕ}

theorem bit_form (t : ℝ) (i : Fin k) :
    form (noise k t) (bit i) = t*N k^2 := by
  rw [form,bil,Fintype.sum_prod_type]
  have h (x : V k) : ∑ y, noise k t (x,y)*bit i x*bit i y = N k*t := by
    simp only [mul_right_comm _ (bit i x),← sum_mul,noise_bit]
    rw [mul_assoc,mul_assoc,← sq,bit_sq,mul_one]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul]
  change N k*(N k*t) = _
  ring

theorem trace_lower {B : Mat (V k)} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : (k:ℝ)*t^2 = 4) (hn : ∀ p, 0 ≤ B p)
    (hc : Close (noise k t) B (5*(t*N k^2/1000))) :
    2*N k^2 ≤ trace B*t^2 := by
  have hN := npos k
  have htB : total B ≤ N k^2 + 5*(t*N k^2/1000) := by
    let C : Cut (V k) := (fun _ => true,fun _ => true)
    have h := (abs_le.mp (hc C)).1
    rw [rect_sub,show rect (noise k t) C = total (noise k t) by simp [C,inside,rect,total],
      show rect B C = total B by simp [C,inside,rect,total],noise_total] at h
    linarith only [h]
  have hb (i : Fin k) : 49/50 * (t*N k^2) ≤ form B (bit i) := by
    have h := (abs_le.mp (transfer hc (bit i) zero_lt_one
      (by intro x; unfold bit sgn; split <;> norm_num))).2
    rw [bit_form] at h
    linarith only [h]
  have hsum : (k:ℝ)*(49/50 * (t*N k^2)) ≤ ∑ p : V k × V k, B p * dot p.1 p.2 := by
    have h := sum_le_sum (s := univ) (fun i _ => hb i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [form,bil,mul_assoc] at h
    simp only [dot,mul_sum]
    rw [sum_comm]
    exact h
  have htrace : 2*t*(∑ p : V k × V k, B p * dot p.1 p.2) - 5*total B ≤ trace B*t^2 := by
    rw [total,trace,mul_sum,mul_sum,← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro p _
    have h : 2*t*dot p.1 p.2 - 5 ≤ (dot p.1 p.2 ^ 2 - k)*t^2 := by
      linarith only [he,sq_nonneg (t * dot p.1 p.2 - 1)]
    linarith only [mul_le_mul_of_nonneg_left h (hn p)]
  apply le_trans _ htrace
  have hk := congrArg (fun u : ℝ => u*N k^2) he
  linarith only [htB,mul_le_mul_of_nonneg_left hsum ht,hk,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (N k)),sq_nonneg (N k)]

theorem barrier {t h : ℝ} (hh : 1 ≤ h) (ht : t*h^4 = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (he : (k:ℝ)*t^2 = 4) (G : Graph (V k))
    (hc : Close (noise k t) G.adj (t*N k^2/1000))
    (hs : Positive.SignedExpansion G.edge (Fin m)) :
    h^10 ≤ 1000 * (m:ℝ) := by
  obtain ⟨d,hb,hd⟩ := trim G hc
  let B := full d G.edge
  have h1 : 2*N k^2 ≤ trace B*t^2 := trace_lower ht0 ht1 he hb.1 hd
  have h2 := trace_bound (B := B) (unit_bound hh ht ht0 ht1 hb hd)
  have h3 : (Module.finrank ℝ (space B) : ℝ) ≤ m := by exact_mod_cast dim_le G.edge d hs
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hr : trace B*t^2*h^10 = trace B*h^2 := by
    calc
      _ = trace B * h^2 * (t*h^4)^2 := by ring
      _ = _ := by rw [ht,one_pow,mul_one]
  have hp := npos k
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ h^10 by positivity),hr,h4]

end GraphRegularity.Cube
