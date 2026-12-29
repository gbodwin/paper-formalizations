import GraphRegularity.Loopless
noncomputable section
open scoped Classical
namespace GraphRegularity.Cube

theorem scale_five_halves {h L ε : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ L)
    (he : ε⁻¹ = L*h^4) :
    (ε⁻¹) ^ (5/2:ℝ) = L ^ (5/2:ℝ) * h^10 := by
  rw [he,Real.mul_rpow hl (by positivity),← Real.rpow_natCast_mul hh 4,
    show (↑(4:ℕ):ℝ)*(5/2) = ↑(10:ℕ) by norm_num,Real.rpow_natCast]

theorem scale_choice (K η : ℝ) (hη : 0 < η) (L : ℕ) (hL : 1 ≤ (L:ℝ)) :
    ∃ (a r : ℕ) (ε : ℝ), 2 ≤ (a:ℝ) ∧ 0 < ε ∧ ε < η ∧
      ε⁻¹ = (L:ℝ)*(a:ℝ)^4 ∧ (r:ℝ) = (ε⁻¹)^2 ∧
      1000*K*r < (a:ℝ)^10 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (1000*K*(L:ℝ)^2) (max η⁻¹ 2))
  have h1 : 1000*K*(L:ℝ)^2 < a := (max_lt_iff.mp ha).1
  obtain ⟨h2,h3⟩ := max_lt_iff.mp (max_lt_iff.mp ha).2
  have h4 : (a:ℝ) ≤ (a:ℝ)^4 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (a:ℝ)) (show 1 ≤ 4 by decide)
  let q := (L:ℝ)*(a:ℝ)^4
  have hq : η⁻¹ < q := h2.trans_le (h4.trans (le_mul_of_one_le_left (by positivity) hL))
  have hp : 0 < q := (inv_pos.mpr hη).trans hq
  refine ⟨a,(L*a^4)^2,q⁻¹,h3.le,inv_pos.mpr hp,?_,inv_inv _,?_,?_⟩
  · simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr hη) hq)
  · simp [q]
  · have hl : 1000*K*(L:ℝ)^2 < (a:ℝ)^2 := by nlinarith
    push_cast
    linarith only [mul_lt_mul_of_pos_right hl (show 0 < (a:ℝ)^8 by positivity)]

theorem loopless_counterexample (C : ℝ) :
    ∃ L : ℕ, 2000*C < (L:ℝ) ∧ 1 ≤ (L:ℝ) ∧
    ∀ K η : ℝ, 0 < η →
    ∃ (ε : ℝ) (k r : ℕ) (G : Graph (V k)),
      0 < ε ∧ ε < η ∧ (r:ℝ) = (ε⁻¹)^2 ∧
      G.node = (fun _ => 1) ∧ (∀ x, G.edge (x,x) = 0) ∧
      (∀ x y, x ≠ y → 0 < G.edge (x,y)) ∧ 0 < total G.adj ∧
      (∀ s : ℕ, Pseudo G.adj (fun _ => 1) s (4 * Real.exp 2 * (total G.adj / 2))) ∧
      ∀ (m : ℕ) (H : Graph (V k)),
        Positive.SignedExpansion H.edge (Fin m) →
        (∀ D, |rect (G.adj - H.adj) D| ≤ C * ε * (total G.adj / 2)) →
        K*r < (m:ℝ) ∧ (ε⁻¹) ^ (5/2:ℝ) ≤ 1000 * (L:ℝ) ^ (5/2:ℝ) * m := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (2000*C) 1)
  obtain ⟨hC,hl⟩ := max_lt_iff.mp hL
  refine ⟨L,hC,hl.le,?_⟩
  intro K η hη
  obtain ⟨a,r,ε,ha,hε,he,hq,hr,hK⟩ := scale_choice K η hη L hl.le
  let k := 4*a^8
  let t := 1/(a:ℝ)^4
  have h4 : (16:ℝ) ≤ (a:ℝ)^4 := by
    convert pow_le_pow_left₀ (by norm_num) ha 4 using 1
    norm_num
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht : t*(a:ℝ)^4 = 1 := div_mul_cancel₀ _ (by linarith)
  have ht1 : t < 1 := by nlinarith
  have hk : (k:ℝ)*t^2 = 4 := by
    rw [show (k:ℝ) = 4*(a:ℝ)^8 by simp [k],
      show 4*(a:ℝ)^8*t^2 = 4*(t*(a:ℝ)^4)^2 by ring,ht]
    norm_num
  let A := eraseLoops (noise k t)
  have hm : N k^2 ≤ 2*total A :=
    (mass_kept ht0 ht1.le (diag_bound ha ht0 ht rfl)).1
  have hp : 0 < total A := by linarith only [hm,sq_pos_of_pos (npos k)]
  refine ⟨ε,k,r,simple k t ht0 ht1.le,hε,he,hr,rfl,fun x => ?_,off_pos ht0 ht1,?_⟩
  · simp [simple,eraseLoops]
  rw [simple_eq]
  refine ⟨hp,fun s => ?_,?_⟩
  · rw [show 4 * Real.exp 2 * (total A / 2) = 2 * Real.exp 2 * total A by ring]
    exact loopless_pseudo hk hm s
  intro m H hs hc
  have heq : (L:ℝ)*ε = t := by
    apply mul_right_cancel₀ (by linarith : (a:ℝ)^4 ≠ 0)
    rw [ht,mul_right_comm,← hq,inv_mul_cancel₀ hε.ne']
  have haC : C*ε*(total A/2) ≤ t*total A/2000 := by
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_right hC.le (mul_pos hε hp).le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (mul_pos hε hp).le]
  have hh := loopless_barrier ha ht0 ht1.le ht (show k = 4*a^8 from rfl)
    H (fun D => (hc D).trans haC) hs
  refine ⟨by linarith only [hh,hK],?_⟩
  rw [scale_five_halves (Nat.cast_nonneg a) (Nat.cast_nonneg L) hq]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (L:ℝ)^(5/2:ℝ) by positivity)).trans_eq (by ring)

end GraphRegularity.Cube
