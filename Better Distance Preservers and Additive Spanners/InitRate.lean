import InitCover
namespace Better.Balls
universe u

def PromoteTest (b e : ℕ) (_r m : ℕ) := b^3*guardScale b e ≤ 64*m

/-- The same n, e, b, D, K, F and scoring scale in both branches.
The first initialization is unconditional. The second retains Lemma 14's
classification with a restricted exact-layer premise. -/
theorem both_initializations {a : ℕ} (ha : 0 < a) :
    ∃ K L : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (b e D : ℕ),
      0 < b → 0 < e → 0 < D → (∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) →
      (∃ H : SimpleGraph V, ∃ I : Initial G H a b D e K (L*D) (guardScale b e) (b^2*e),
        Classified I (PromoteTest b e)) ∧
      (MiddleGuards G b e D K →
        ∃ H : SimpleGraph V, ∃ I : Initial G H a b D e K (L*D) (b*e) (b^2*e),
          Classified I (fun r m => PrintedLarge r e m)) := by
  obtain ⟨K,L,hk,ok⟩ := promoted_uniform.{u} ha
  refine ⟨K,L,?_⟩
  intro V inst G b e D hb he hd dil
  have inner : Promoted.{u} (Fintype.card V) K (L*D) b e := ok _ b e D hb he hd dil
  constructor
  · exact classified_cover G ha dil inner (PromoteTest b e) le_rfl
      (fun _ _ _ h => h) (fun _ _ rad _ small => guard_choice hb hk rad small)
  intro mid
  apply classified_cover G ha dil inner _ (guard_le b e) (fun _ _ rad h => printed_volume rad h)
  intro v r rad ub small
  by_cases vol : b^3*guardScale b e ≤ 64*(ball G v (2*r)).card
  · exact mid v r rad ub vol small
  exact guard_choice hb hk rad vol

/-- Complete initialization at the intended balance for every real density.
Only the final implication invokes a hypothesis about completed sweeps. -/
theorem initialization_rate {j : ℕ} {ε : ℝ} (hj : 0 < j) (slack : 1 ≤ ε*j) :
    ∃ (K L : ℕ) (C : ℝ), 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
      1 ≤ E → E ≤ (Fintype.card V : ℝ)^(1/3:ℝ) →
      let e := ⌊E⌋₊
      ∃ (b D : ℕ) (H : SimpleGraph V)
        (I : Initial G H (14*j) b D e K (L*D) (guardScale b e) (b^2*e)),
        0 < b ∧ 0 < D ∧ D^(14*j) ≤ Fintype.card V ∧
        8*Fintype.card V ≤ b^7*e^3 ∧ b^7*e^3 ≤ 1024*Fintype.card V ∧
        Classified I (PromoteTest b e) ∧
        (H.edgeSet.ncard:ℝ) ≤ C*Fintype.card V*E ∧
        (ErrorBound b D (L*D):ℝ) ≤ C*(Fintype.card V:ℝ)^(3/7+ε)/E^(9/7:ℝ) ∧
        (Contacts I → ∃ J : SimpleGraph V, Spans G J (ErrorBound b D (L*D)) ∧
          (J.edgeSet.ncard:ℝ) ≤ C*Fintype.card V*E) := by
  let A := 14*j
  have ha : 0 < A := by unfold A; omega
  obtain ⟨K,L,init⟩ := both_initializations.{u} ha
  let U := (1+(K+2))*4^A
  let T := scaleConstant^j*(1+L^A)
  let C := U+T+1
  have hc : 0 < C := by unfold C; omega
  refine ⟨K,L,(2:ℝ)^9*C,by positivity,?_⟩
  intro V inst G E low high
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
  obtain ⟨H,I,ok⟩ := (init G b e D hb pos hd dil).1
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
  refine ⟨b,D,H,I,hb,hd,dn,lo,hi,ok,bound _ (I.size.trans ?_),real_error hj slack hc hn low
    (err.trans (Nat.mul_le_mul_right _ (show T ≤ C by unfold C; omega))),?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  intro cheap
  obtain ⟨J,span,cost⟩ := contacts_finite hb pos cheap
  exact ⟨J,span,bound _ cost⟩
end Better.Balls
