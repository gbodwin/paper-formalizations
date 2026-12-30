import OnlineReachabilityPreservers.OffBaseAverage

/-! Dyadic estimate for the residual samples. Their linear moment is
proportional to D times the sample size. Its sum is covered by the
last nonlinear term, even when the path length cap is large. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
private theorem squared_weight {k A z x t : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    (Real.sqrt k*(A*z^(t/2)*x^(1-t/2)))^2 = k*A^2*z^t*x^(2-t) := by
  have expZ : (z^(t/2))^2 = z^t := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz, div_mul_cancel₀ t (by norm_num)]
  have expX : (x^(1-t/2))^2 = x^(2-t) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [mul_pow, Real.sq_sqrt hk, mul_pow, mul_pow, expZ, expX]
  ring

theorem absorb {ℓ d h b : ℝ} (hl : 1 ≤ ℓ) (_hd : 0 < d) (hh : 1 ≤ h)
    (hb₀ : 1/2 < b) (hb₁ : b ≤ 1) :
    d*(ℓ*(d*h))*h^((1-b)/b) ≤ ℓ^(1/b)*d^2*h^((4*b-2*b^2-1)/b^2) := by
  let g := (1-b)/b
  let x₀ := h^g
  let w := (4*b-2*b^2-1)/b^2
  let F := ℓ^(1/b)*d^2*h^w
  have hℓ := zero_lt_one.trans_le hl
  have hp := zero_lt_one.trans_le hh
  have hb : 0 < b := by linarith
  have w_eq : (1/b)+g*(2-1/b) = w := by
    dsimp only [g, w]
    field_simp
    ring
  have first_eq : 1+g = 1/b := by
    dsimp only [g]
    field_simp
    ring
  have eL : 1 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
  have ew : 1/b ≤ w := by
    have g0 : 0 ≤ g := div_nonneg (by linarith) hb.le
    have e0 : 0 ≤ 2-1/b := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hb).mpr (by linarith)
    rw [← w_eq]
    linarith only [mul_nonneg g0 e0]
  have absorb : ℓ*d^2*h^(1/b) ≤ F := by
    have hℓ' : ℓ ≤ ℓ^(1/b) := by
      conv_lhs => rw [← Real.rpow_one ℓ]
      exact Real.rpow_le_rpow_of_exponent_le hl eL
    have hh' := Real.rpow_le_rpow_of_exponent_le hh ew
    exact mul_le_mul (mul_le_mul_of_nonneg_right hℓ' (sq_nonneg d)) hh'
      (Real.rpow_nonneg hp.le _) (mul_nonneg (Real.rpow_nonneg hℓ.le _) (sq_nonneg d))
  have hprod : h*x₀ = h^(1/b) := calc
    _ = h^(1:ℝ)*h^g := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp, first_eq]
  calc
    _ = ℓ*d^2*(h*x₀) := by dsimp only [x₀,g]; ring
    _ ≤ _ := by rw [hprod]; exact absorb

set_option maxHeartbeats 600000 in
/-- Combine the bucket moment, size bounds, and dyadic norm bound. -/
theorem residual {C a b : ℝ} (hC : 1 ≤ C) (ha₀ : 7/10 ≤ a)
    (ha₁ : a < 3/4) (hb₀ : 2/3 ≤ b) (hb₁ : b ≤ 3/4) :
    ∃ A > 0, ∀ {I : Type*} [Fintype I] (n L D h : ℕ),
      0 < Fintype.card I → 0 < h → h ≤ L → h ≤ D → n*D ≤ 4*Fintype.card I*L →
      ∀ (sizes : ℕ → I → ℕ) (R : ℕ → ℝ) (Q : ℝ),
      0 ≤ Q →
      (∀ j i, sizes j i * 2^j ≤ L*D*(h+1)) →
      (∀ j, C < (2:ℝ)^j →
        let y : ℝ := (D:ℝ)*h
        let x : ℝ := (2:ℝ)^j
        uniformMean (fun i => (sizes j i : ℝ)) ≤
          (n:ℝ)*(C*y/x+(C*y^a/x)^(1/(2*a-1))+(C*y^(2-2*b)/x)^(1/(1-b)))/(Fintype.card I:ℝ)) →
      (∀ j, let P (t : ℝ) := uniformMean (fun i => (sizes j i : ℝ)^t)
        R j ≤ (4*C*(D:ℝ))*P 1 +
          ((1/(3-4*a)+1)*C^(1/(2-2*a))*(D:ℝ)^((3-4*a)/(2-2*a)))*P (3/2) +
          ((1/(2*b-1)+1)*C^(1/b)*(D:ℝ)^((2*b-1)/b))*P (1/b)) →
      Real.sqrt Q ≤ 2*∑ j ∈ range (Nat.log 2 D+1), (2:ℝ)^j*Real.sqrt (R j) →
      let ℓ : ℝ := L
      let d : ℝ := D
      let u : ℝ := h
      Q ≤ A*(ℓ^2*d^2 +
          ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*u^((2*b+1)/(2*b)) +
          ℓ^(1/b)*d^2*u^((4*b-2*b^2-1)/b^2)) := by
  have bpos : 0 < b := by linarith
  have hb : 1/2 < b := by linarith
  have ib₀ : 1 ≤ 1/b := (le_div_iff₀ bpos).mpr (by linarith)
  have ib₁ : 1/b < 2 := (div_lt_iff₀ bpos).mpr (by linarith)
  obtain ⟨A₁, hA₁, root₁⟩ := lemma34_size_sqrt_sum_from_counts hC ha₀ ha₁ hb₀ hb₁
    (show (1:ℝ) ≤ 1 by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, root₂⟩ := lemma34_size_sqrt_sum_from_counts hC ha₀ ha₁ hb₀ hb₁
    (show (1:ℝ) ≤ 3/2 by norm_num) (by norm_num)
  obtain ⟨A₃, hA₃, root₃⟩ := lemma34_size_sqrt_sum_from_counts hC ha₀ ha₁ hb₀ hb₁ ib₀ ib₁
  let c₂ := (1/(3-4*a)+1)*C^(1/(2-2*a))
  let c₃ := (1/(2*b-1)+1)*C^(1/b)
  let k₁ := 4*C*A₁^2
  let k₂ := c₂*A₂^2
  let k₃ := c₃*A₃^2
  let K := 1+k₁+k₂+k₃
  have d₂ : 0 < 3-4*a := by linarith
  have d₃ : 0 < 2*b-1 := by linarith
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := mul_nonneg hc₂ (sq_nonneg _)
  have hk₃ : 0 ≤ k₃ := mul_nonneg hc₃ (sq_nonneg _)
  have hK : 0 < K := by dsimp only [K]; linarith only [hk₁,hk₂,hk₃]
  refine ⟨12*K, by positivity, ?_⟩
  intro I _ n L D h hp hh hL hD ratio sizes R Q q0 size tail moments normBound
  dsimp only
  let ℓ : ℝ := L
  let d : ℝ := D
  let u : ℝ := h
  let z := ℓ*(d*u)
  let x₀ := u^((1-b)/b)
  let γ := (3-4*a)/(2-2*a)
  let e := (2*b-1)/b
  let weight₁ := 4*C*d
  let weight₂ := c₂*d^γ
  let weight₃ := c₃*d^e
  let J := range (Nat.log 2 D+1)
  let P (j : ℕ) (base : I) := (sizes j base:ℝ)
  let M (t : ℝ) (j : ℕ) := uniformMean (fun base => (P j base)^t)
  let W (t : ℝ) := ∑ j ∈ J, (2:ℝ)^j*Real.sqrt (M t j)
  have L0 := hh.trans_le hL
  have D0 := hh.trans_le hD
  have ℓp : 0 < ℓ := Nat.cast_pos.mpr L0
  have dp : 0 < d := Nat.cast_pos.mpr D0
  have up : 0 < u := Nat.cast_pos.mpr hh
  have zp : 0 < z := mul_pos ℓp (mul_pos dp up)
  have xp : 0 < x₀ := Real.rpow_pos_of_pos up _
  have l₁ : 0 ≤ weight₁ := by dsimp only [weight₁]; positivity
  have l₂ : 0 ≤ weight₂ := mul_nonneg hc₂ (Real.rpow_nonneg dp.le _)
  have l₃ : 0 ≤ weight₃ := mul_nonneg hc₃ (Real.rpow_nonneg dp.le _)
  have m0 (t : ℝ) (j : ℕ) : 0 ≤ M t j :=
    div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have per (j : ℕ) : Real.sqrt (R j) ≤
      Real.sqrt weight₁*Real.sqrt (M 1 j) +
      Real.sqrt weight₂*Real.sqrt (M (3/2) j) + Real.sqrt weight₃*Real.sqrt (M (1/b) j) := by
    have bound : R j ≤ weight₁*M 1 j+weight₂*M (3/2) j+weight₃*M (1/b) j := by
      exact moments j
    calc
      _ ≤ Real.sqrt (weight₁*M 1 j+weight₂*M (3/2) j+weight₃*M (1/b) j) := Real.sqrt_le_sqrt bound
      _ ≤ Real.sqrt (weight₁*M 1 j)+Real.sqrt (weight₂*M (3/2) j)+Real.sqrt (weight₃*M (1/b) j) := by
        have c₁ := mul_nonneg l₁ (m0 1 j)
        have c₂ := mul_nonneg l₂ (m0 (3/2) j)
        have c₃ := mul_nonneg l₃ (m0 (1/b) j)
        exact (sqrt_add_le_nonneg (add_nonneg c₁ c₂) c₃).trans
          (add_le_add (sqrt_add_le_nonneg c₁ c₂) le_rfl)
      _ = _ := by rw [Real.sqrt_mul l₁, Real.sqrt_mul l₂, Real.sqrt_mul l₃]
  have step : (∑ j ∈ J, (2:ℝ)^j*Real.sqrt (R j)) ≤
      Real.sqrt weight₁*W 1+Real.sqrt weight₂*W (3/2)+Real.sqrt weight₃*W (1/b) := calc
    _ ≤ ∑ j ∈ J, (2:ℝ)^j*(Real.sqrt weight₁*Real.sqrt (M 1 j) +
        Real.sqrt weight₂*Real.sqrt (M (3/2) j)+Real.sqrt weight₃*Real.sqrt (M (1/b) j)) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (per j) (pow_nonneg (by norm_num) j))
    _ = ∑ j ∈ J, (Real.sqrt weight₁*((2:ℝ)^j*Real.sqrt (M 1 j)) +
        Real.sqrt weight₂*((2:ℝ)^j*Real.sqrt (M (3/2) j)) +
        Real.sqrt weight₃*((2:ℝ)^j*Real.sqrt (M (1/b) j))) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [W, sum_add_distrib, ← mul_sum]
  let U₁ := Real.sqrt weight₁*(A₁*z^(1/2:ℝ)*x₀^(1-1/2:ℝ))
  let U₂ := Real.sqrt weight₂*(A₂*z^((3/2:ℝ)/2)*x₀^(1-(3/2:ℝ)/2))
  let U₃ := Real.sqrt weight₃*(A₃*z^((1/b)/2)*x₀^(1-(1/b)/2))
  have g₁ : W 1 ≤ A₁*z^(1/2:ℝ)*x₀^(1-1/2:ℝ) :=
    root₁ n L D h hp L0 hh hD ratio sizes size tail
  have g₂ : W (3/2) ≤ A₂*z^((3/2:ℝ)/2)*x₀^(1-(3/2:ℝ)/2) :=
    root₂ n L D h hp L0 hh hD ratio sizes size tail
  have g₃ : W (1/b) ≤ A₃*z^((1/b)/2)*x₀^(1-(1/b)/2) :=
    root₃ n L D h hp L0 hh hD ratio sizes size tail
  have root : Real.sqrt Q ≤ 2*(U₁+U₂+U₃) := calc
    _ ≤ 2*∑ j ∈ J, (2:ℝ)^j*Real.sqrt (R j) := normBound
    _ ≤ 2*(Real.sqrt weight₁*W 1+Real.sqrt weight₂*W (3/2)+Real.sqrt weight₃*W (1/b)) :=
      mul_le_mul_of_nonneg_left step (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left g₁ (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left g₂ (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left g₃ (Real.sqrt_nonneg _))) (by norm_num)
  have nonneg₁ : 0 ≤ U₁ := by dsimp only [U₁]; positivity
  have nonneg₂ : 0 ≤ U₂ := by dsimp only [U₂]; positivity
  have nonneg₃ : 0 ≤ U₃ := by dsimp only [U₃]; positivity
  have qBound : Q ≤ 12*(U₁^2+U₂^2+U₃^2) := calc
    _ = (Real.sqrt Q)^2 := (Real.sq_sqrt q0).symm
    _ ≤ (2*(U₁+U₂+U₃))^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr root
    _ ≤ _ := by nlinarith only [sq_nonneg (U₁-U₂), sq_nonneg (U₂-U₃), sq_nonneg (U₃-U₁)]
  let F₁ := ℓ^2*d^2
  let F₂ := ℓ^(3/2:ℝ)*d^(3/2+γ)*u^((2*b+1)/(2*b))
  let F₃ := ℓ^(1/b)*d^2*u^((4*b-2*b^2-1)/b^2)
  have f₁ : 0 ≤ F₁ := by dsimp only [F₁]; positivity
  have f₂ : 0 ≤ F₂ := by dsimp only [F₂]; positivity
  have f₃ : 0 ≤ F₃ := by dsimp only [F₃]; positivity
  have ℓ1 : 1 ≤ ℓ := by change (1:ℝ) ≤ L; exact_mod_cast (show 1 ≤ L from L0)
  have u1 : 1 ≤ u := by change (1:ℝ) ≤ h; exact_mod_cast (show 1 ≤ h from hh)
  obtain ⟨_,p₂,p₃⟩ := lemma34_weighted_powers (a := a) ℓ1 dp u1 hb (by linarith)
  have U1Bound : U₁^2 ≤ k₁*(F₁+F₃) := calc
    _ = weight₁*A₁^2*z^(1:ℝ)*x₀^(2-1:ℝ) := squared_weight l₁ zp.le xp.le
    _ = k₁*(d*z*x₀) := by norm_num [Real.rpow_one]; dsimp only [k₁, weight₁]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((absorb ℓ1 dp u1 hb (by linarith)).trans (le_add_of_nonneg_left f₁)) hk₁
  have U2Bound : U₂^2 = k₂*F₂ := calc
    _ = weight₂*A₂^2*z^(3/2:ℝ)*x₀^(2-3/2:ℝ) := squared_weight l₂ zp.le xp.le
    _ = k₂*(d^γ*z^(3/2:ℝ)*x₀^(1/2:ℝ)) := by norm_num; dsimp only [k₂, weight₂]; ring
    _ = _ := by rw [p₂]
  have U3Bound : U₃^2 = k₃*F₃ := calc
    _ = weight₃*A₃^2*z^(1/b)*x₀^(2-1/b) := squared_weight l₃ zp.le xp.le
    _ = k₃*(d^e*z^(1/b)*x₀^(2-1/b)) := by dsimp only [k₃, weight₃]; ring
    _ = _ := by rw [p₃]
  have powers : U₁^2+U₂^2+U₃^2 ≤ K*(F₁+F₂+F₃) := by
    rw [U2Bound, U3Bound]
    calc
      _ ≤ k₁*(F₁+F₃)+k₂*F₂+k₃*F₃ := add_le_add (add_le_add U1Bound le_rfl) le_rfl
      _ = k₁*F₁+k₂*F₂+(k₁+k₃)*F₃ := by ring
      _ ≤ K*F₁+K*F₂+K*F₃ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) f₁)
          (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) f₂))
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) f₃)
      _ = _ := by ring
  exact qBound.trans ((mul_le_mul_of_nonneg_left powers (by norm_num)).trans_eq (by ring))

end OnlineReachabilityPreservers.Late
