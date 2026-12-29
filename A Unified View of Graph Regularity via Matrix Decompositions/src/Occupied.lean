import T13
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.FiniteUpper
variable {V : Type} [Fintype V] {G : Graph V} {C η p : ℝ}

def endpoint (G : Graph V) (C η : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (f : V → J), Function.Surjective f →
    (Fintype.card J : ℝ) ≤ η⁻¹ → ∀ z,
    (∑ v ∈ cell f z, G.adj v) / pairVol G f z ≤ C * edges G / mass G.node ^ 2

theorem endpoint_finite (h : endpoint G C η) (hp : 0 < p) :
    regular G C η p := by
  rw [regular_iff]
  intro J _ f hs hc
  rcases isEmpty_or_nonempty V with hem|hn
  · simp [mass,Real.zero_rpow (inv_ne_zero hp.ne')]
  have hm : 0 < mass G.node := sum_pos (fun i _ => G.positive i) univ_nonempty
  let K := C * edges G / mass G.node ^ 2
  have hn (z) : 0 ≤ density G.adj G.node f z :=
    div_nonneg (sum_nonneg (fun v _ => G.adj_nonneg v)) (weight_nonneg _ _ _)
  have bound (z) : density G.adj G.node f z ≤ K := by
    simpa only [density,K,pairVol_eq] using h J f hs hc z
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have hk := (hn (f i,f i)).trans (bound _)
  have norm : (∑ z, weight G.node f z / mass G.node ^ 2) = 1 := by
    rw [← sum_div,total_weight G.positive,div_self (by positivity)]
  have b := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn z) (bound z) hp.le)
      (div_nonneg (weight_nonneg G.node f z) (sq_nonneg (mass G.node)))
  rw [← sum_mul,norm,one_mul] at b
  refine (Real.rpow_le_rpow ?_ b (by positivity : 0 ≤ 1/p)).trans_eq ?_
  · exact sum_nonneg fun z _ => mul_nonneg (div_nonneg (weight_nonneg _ _ _) (sq_nonneg _))
      (Real.rpow_nonneg (hn z) _)
  · rw [one_div,Real.rpow_rpow_inv hk hp.ne']

theorem theorem13_endpoint (hη : 0 < η) (hC : 0 ≤ C) (h : endpoint G C η) :
    Pseudo G.adj G.node (logRounds η) (C * edges G) :=
  theorem13_finite hη hC le_rfl (endpoint_finite h (by norm_num : (0:ℝ) < 2))

theorem endpoint_increments [Nonempty V] (hη : 0 < η) (hC : 0 ≤ C) (h : endpoint G C η) :
    Real.sqrt (∑ i ∈ range (logRounds η),
      phi (input G.adj G.node) (atom G.node) i ^ 2) ≤ C * edges G / mass G.node :=
  theorem13_increments hη hC le_rfl (endpoint_finite h (by norm_num : (0:ℝ) < 2))

end GraphRegularity.FiniteUpper
