import BandLower
import BandUpper
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

theorem band_barrier {h : ℝ} {m : ℕ} (hh : 2 ≤ h) (ht : t*h^4 = 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : (k:ℝ)*t^2 = 4) (G : Graph (V k))
    (hc : Close (band k t) G.adj (t*total (band k t)/1000))
    (hs : Positive.SignedExpansion G.edge (Fin m)) :
    h^10 ≤ 5000 * 36 * Real.exp 4 * m := by
  obtain ⟨d,hb,hd⟩ := trim_degree band_bdd.2.2 G hc
  let B := full d G.edge
  let T := total (band k t)
  have h1 : 4*T/5 ≤ trace B*t^2 := band_lower ht0 ht1 he hb.1 hd
  have h2 := band_trace (by linarith) ht hb hd
  have h3 : (Module.finrank ℝ (space B) : ℝ) ≤ m := by exact_mod_cast dim_le G.edge d hs
  have hr : trace B*t^2*h^10 = trace B*h^2 := by
    calc
      _ = trace B * h^2 * (t*h^4)^2 := by ring
      _ = _ := by rw [ht,one_pow,mul_one]
  have dens : N k^2 ≤ 36 * Real.exp 4 * T := band_dense he ht0 ht1
  have hp : 0 < T := pos_of_mul_pos_right ((sq_pos_of_pos (npos k)).trans_le dens) (by positivity)
  have hx : 4*h^4 ≤ h^10 := by
    have hy : 4 ≤ h^6 := by
      have hy := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 6
      linarith
    exact (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ h^4)).trans_eq (by ring)
  have hm : (Module.finrank ℝ (space B) : ℝ)*N k^2 ≤ (m:ℝ)*(36 * Real.exp 4 * T) :=
    mul_le_mul h3 dens (by positivity) (by positivity)
  change trace B * h^2 ≤ h^4 * T + 2324*N k^2 * Module.finrank ℝ (space B) at h2
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ h^10 by positivity),hr,h2,hm,
    mul_le_mul_of_nonneg_right hx hp.le,show 0 ≤ T*Real.exp 4*m by positivity]

theorem unweighted_counterexample (C : ℝ) :
    ∃ L : ℕ, 500*C < (L:ℝ) ∧ 1 ≤ (L:ℝ) ∧
    ∀ K η : ℝ, 0 < η →
    ∃ (ε : ℝ) (k r : ℕ) (G : Graph (V k)),
      0 < ε ∧ ε < η ∧ (r:ℝ) = (ε⁻¹)^2 ∧
      G.node = (fun _ => 1) ∧ (∀ x, G.edge (x,x) = 0) ∧
      (∀ p, G.edge p = 0 ∨ G.edge p = 1) ∧
      (∀ x y, degree G.adj x = degree G.adj y) ∧
      0 < total G.adj ∧ N k^2 ≤ 36*Real.exp 4 * total G.adj ∧
      (∀ s : ℕ, Pseudo G.adj (fun _ => 1) s (12 * Real.exp 2 * (total G.adj / 2))) ∧
      ∀ (m : ℕ) (H : Graph (V k)),
        Positive.SignedExpansion H.edge (Fin m) →
        (∀ D, |rect (G.adj - H.adj) D| ≤ C * ε * (total G.adj / 2)) →
        K*r < (m:ℝ) ∧ (ε⁻¹) ^ (5/2:ℝ) ≤ 5000*36*Real.exp 4 * (L:ℝ) ^ (5/2:ℝ) * m := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (500*C) 1)
  obtain ⟨hC,hl⟩ := max_lt_iff.mp hL
  refine ⟨L,hC,hl.le,?_⟩
  intro K η hη
  obtain ⟨a,r,ε,ha,hε,he,hq,hr,hK⟩ := scale_choice (5000*36*Real.exp 4*K/1000) η hη L hl.le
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
  have big : 12 < t*k := by
    rw [show (k:ℝ) = 4*(a:ℝ)^8 by simp [k],
      show t*(4*(a:ℝ)^8) = 4*(a:ℝ)^4*(t*(a:ℝ)^4) by ring,ht]
    linarith
  let A := band k t
  have hd := band_dense hk ht0 ht1.le
  have hp : 0 < total A :=
    pos_of_mul_pos_right ((sq_pos_of_pos (npos k)).trans_le hd) (by positivity)
  refine ⟨ε,k,r,bandGraph k t,hε,he,hr,rfl,fun x => ?_,band01,?_⟩
  · simp [bandGraph,band,dot_self,big.not_ge]
  rw [band_eq]
  refine ⟨regular_band,hp,hd,band_pseudo hd,?_⟩
  intro m H hs hc
  have heq : (L:ℝ)*ε = t := by
    apply mul_right_cancel₀ (by linarith : (a:ℝ)^4 ≠ 0)
    rw [ht,mul_right_comm,← hq,inv_mul_cancel₀ hε.ne']
  have haC : C*ε*(total A/2) ≤ t*total A/1000 := by
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_right hC.le (mul_pos hε hp).le]
  have hh := band_barrier ha ht ht0 ht1.le hk H (fun D => (hc D).trans haC) hs
  refine ⟨?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ Real.exp 4)
    linarith only [hh,hK]
  rw [scale_five_halves (Nat.cast_nonneg a) (Nat.cast_nonneg L) hq]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (L:ℝ)^(5/2:ℝ) by positivity)).trans_eq (by ring)

end GraphRegularity.Cube
