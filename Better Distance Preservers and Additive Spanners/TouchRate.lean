import TouchCover
namespace Better.Balls
universe u

/-- Witness for the actual modified-cutoff sweep, with the original score
parameter b²e and the stronger load estimate internal to the proof. -/
theorem touch_initial {a : ℕ} (ha : 0 < a) :
    ∃ K L : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (b e D : ℕ),
      0 < b → 0 < e → 0 < D → (∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) →
      8*Fintype.card V ≤ b^7*e^3 → e^2 ≤ b →
      ∃ H : SimpleGraph V, ∃ I : Initial G H a b D e K (L*D) (guardScale b e) (b^2*e),
        Classified I (PromoteTest b e) ∧ PrefixBudget I := by
  obtain ⟨K,L,hk,inner⟩ := strong_inner.{u} a
  refine ⟨K,L+1,?_⟩
  intro V inst G b e D hb he hd dil bal small
  obtain ⟨hz,room⟩ := contact_scale a b e he small
  obtain ⟨H,I,c⟩ := cover_at G hz ha dil (inner _ b e D hb he hd small)
    (PromoteTest b e) le_rfl (fun _ _ _ h => h)
      (fun _ _ rad _ low => guard_choice hb hk rad low)
  rw [add_mul,one_mul]
  exact ⟨H,I.padded hz,c,contacts_of_scale I hb he hz bal room⟩

theorem small_scale {e b n : ℕ} (he : 0 < e) (low : 8*n ≤ b^7*e^3)
    (light : e^17 ≤ n) : e^2 ≤ b := by
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos he 3)
  rw [← pow_mul,← pow_add]
  exact light.trans (by omega)

/-- Extension from bounded density to a polynomial interval. -/
theorem touch_rate {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C
      (fun n E => E ≤ (n:ℝ)^(1/17:ℝ)) := by
  obtain ⟨j,hj,slack⟩ := epsilon_index pos
  let A := 14*j
  have ha : 0 < A := by unfold A; omega
  obtain ⟨K,L,init⟩ := touch_initial.{u} ha
  let U := (1+(K+2))*4^A
  let T := scaleConstant^j*(1+L^A)
  let C := U+T+1
  have hc : 0 < C := by unfold C; omega
  refine ⟨(2:ℝ)^9*C,by positivity,?_⟩
  intro V inst G E low high light
  let e := ⌊E⌋₊
  have pos : 0 < e := (Nat.one_le_floor_iff E).mpr low
  have fl := Nat.floor_le (show 0 ≤ E by linarith)
  have range : e^3 ≤ Fintype.card V := by
    have m := pow_le_pow_left₀ (by positivity) (fl.trans high) 3
    rw [← Real.rpow_mul_natCast (by positivity)] at m
    norm_num at m
    exact_mod_cast m
  have hn := (pow_pos pos 3).trans_le range
  obtain ⟨b,hb,lo,hi⟩ := choose_scale pos range
  obtain ⟨D,hd,dn,dil⟩ := choose_dilation hn ha
  have tiny : e^17 ≤ Fintype.card V := by
    have m := pow_le_pow_left₀ (by positivity) (fl.trans light) 17
    rw [← Real.rpow_mul_natCast (by positivity)] at m
    norm_num at m
    exact_mod_cast m
  obtain ⟨H,I,_,ok⟩ := init G b e D hb pos hd dil lo (small_scale pos lo tiny)
  have factor : (L*D)^A ≤ L^A*Fintype.card V := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ dn
  have err := error_rate hd dn factor hi
  have bound (p : ℕ) (cost : p ≤ (1+(K+2)*e)*(4^A*Fintype.card V)) :
      (p:ℝ) ≤ 2^9*C*Fintype.card V*E := by
    have sz : p ≤ U*Fintype.card V*e := by
      apply cost.trans
      have q : 1+(K+2)*e ≤ (1+(K+2))*e := by rw [add_mul 1,one_mul]; omega
      apply (Nat.mul_le_mul_right _ q).trans
      unfold U
      ring_nf
      exact le_rfl
    have s : (p:ℝ) ≤ (U:ℝ)*Fintype.card V*e := by exact_mod_cast sz
    have u : (U:ℝ) ≤ C := by exact_mod_cast (show U ≤ C by unfold C; omega)
    apply s.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (U:ℝ) ≤ 2^9*C) (by positivity))
      fl (by positivity) (by positivity)
  obtain ⟨J,⟨sub,span⟩,cost⟩ := contacts_finite hb pos ok.completed
  exact ⟨J,_,sub,span,bound _ cost,real_error hj slack hc hn low
    (err.trans (Nat.mul_le_mul_right _ (show T ≤ C by unfold C; omega)))⟩
end Better.Balls
