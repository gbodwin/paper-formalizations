import GraphRegularity.Barrier
noncomputable section
open scoped Classical
namespace GraphRegularity.Cube

-- Arbitrary error and length constants, and an arbitrary lower cutoff.
-- The input has a single witness for every projection budget simultaneously.
theorem lemma10_counterexample (C K : ℝ) (R : ℕ) :
    ∃ (k r : ℕ) (G : Graph (V k)), R < r ∧ 0 < total G.adj ∧
      (∀ s : ℕ, Pseudo G.adj (fun _ => 1) s (Real.exp 2 * total G.adj)) ∧
      ∀ (m : ℕ) (H : Graph (V k)), (m:ℝ) ≤ K*r →
        Positive.SignedExpansion H.edge (Fin m) →
        ∃ D, C * total G.adj < |rect (G.adj - H.adj) D| * Real.sqrt r := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1000*C) 1)
  obtain ⟨a,ha⟩ := exists_nat_gt (max (1000*K*(L:ℝ)^2) ((R:ℝ)+1))
  let h : ℝ := a
  have hL1 : 1 ≤ (L:ℝ) := (max_lt_iff.mp hL).2.le
  have ha1 : (R:ℝ) + 1 < h := (max_lt_iff.mp ha).2
  have hh : 1 ≤ h := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have hp : 0 < h := by linarith
  have hl : 0 < (L:ℝ) := by linarith
  let k := 4*a^8
  let r := (L*a^4)^2
  let t : ℝ := 1/h^4
  have ht : t*h^4 = 1 := div_mul_cancel₀ _ (by positivity)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have h4 : 1 ≤ h^4 := one_le_pow₀ hh
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr h4
  have he : (k:ℝ)*t^2 = 4 := by
    have hk : (k:ℝ) = 4*h^8 := by simp [k,h]
    rw [hk,show 4*h^8*t^2 = 4*(t*h^4)^2 by ring,ht]
    norm_num
  have hr : (r:ℝ) = ((L:ℝ)*h^4)^2 := by simp [r,h]
  have hsr : Real.sqrt r = (L:ℝ)*h^4 := by rw [hr,Real.sqrt_sq (by positivity)]
  have hpos : 0 < Real.sqrt r := by rw [hsr]; positivity
  have hR : R < r := by
    have h1 : h ≤ h^4 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ 4 by decide)
    have h2 : h^4 ≤ (L:ℝ)*h^4 := le_mul_of_one_le_left (by positivity) hL1
    have h3 : (R:ℝ) < (r:ℝ) := by
      rw [hr]
      nlinarith only [ha1,h1,h2,hh,sq_nonneg ((L:ℝ)*h^4 - 1)]
    exact_mod_cast h3
  refine ⟨k,r,graph k t ht0 ht1,hR,?_⟩
  rw [graph_eq,noise_total]
  have hn := npos k
  refine ⟨by positivity,fun s => ?_,?_⟩
  · simpa only [noise_total] using noise_pseudo he s
  intro m H hm hs
  by_contra! hbad
  have hc : Close (noise k t) H.adj (t*N k^2/1000) := by
    intro D
    apply le_of_mul_le_mul_right _ hpos
    apply (hbad D).trans
    rw [hsr,show t*N k^2/1000*((L:ℝ)*h^4) = t*h^4*((L:ℝ)*N k^2/1000) by ring,ht,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (max_lt_iff.mp hL).1.le (sq_nonneg (N k))]
  have hbar := barrier hh ht ht0 ht1 he H hc hs
  have hlarge : 1000*K*(L:ℝ)^2 < h^2 := by
    have h0 : 1000*K*(L:ℝ)^2 < h := (max_lt_iff.mp ha).1
    nlinarith
  rw [hr] at hm
  linarith only [hm,hbar,mul_lt_mul_of_pos_right hlarge (show 0 < h^8 by positivity)]

end GraphRegularity.Cube
