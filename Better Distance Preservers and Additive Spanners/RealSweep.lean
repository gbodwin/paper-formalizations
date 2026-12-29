import EventCounts
namespace Better.Balls
open Finset Real
universe u

/-- Integral walk prices make this exactly the printed comparison. -/
theorem price_real {V : Type*} {G H : SimpleGraph V} {P : Ledger V} {x y : V}
    (n : ℕ) {R : ℝ} (pos : 0 ≤ R) :
    Price G H P x y (n+⌊R⌋₊) ↔ ∃ k : ℕ, Price G H P x y k ∧ (k:ℝ) ≤ n+R := by
  constructor
  · exact fun p => ⟨_,p,by rw [Nat.cast_add];linarith [Nat.floor_le pos]⟩
  rintro ⟨k,p,lo⟩
  apply p.weaken
  by_cases h : n ≤ k
  · have d : k-n ≤ ⌊R⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h];linarith)
    omega
  omega

theorem target_error {n b D : ℕ} {β ε : ℝ}
    (pos : 0 < ε) (hn : 0 < n) (hβ : 1 ≤ β)
    (ub : (b:ℝ)^3 ≤ 8*β) (d : (D:ℝ) ≤ (n:ℝ)^ε) :
    (↑(2*radiusCost b D+⌊β*(n:ℝ)^(29*ε)⌋₊):ℝ) ≤ 129*β*(n:ℝ)^(29*ε) := by
  have bp : 0 < β := by linarith
  have hi := d.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith : ε ≤ 29*ε))
  have bound := mul_le_mul ub hi (by positivity) (by positivity)
  unfold radiusCost
  push_cast
  linarith only [bound,Nat.floor_le (show 0 ≤ β*(n:ℝ)^(29*ε) by positivity)]

/-- Real density and target with the actual purchase threshold,
current-volume layer test, and charges counted with multiplicity. -/
theorem real_sweep (conj : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ a K : ℕ, 0 < a ∧ 1 ≤ ε*a ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      2^a ≤ Fintype.card V → ∀ β E : ℝ, 1 ≤ β → 1 ≤ E →
      ∃ (b e D : ℕ) (H : SimpleGraph V)
        (I : Initial G H a b D e (2*K+internalK a) (internalFactor D) (b*e) (b^2*e)),
        let T := ⌊β*(Fintype.card V:ℝ)^(29*ε)⌋₊
        0 < b ∧ 0 < e ∧ β ≤ (b:ℝ)^3 ∧ (b:ℝ)^3 ≤ 8*β ∧ E ≤ (e:ℝ) ∧ (e:ℝ) ≤ 2*E ∧
        (D:ℝ) ≤ (Fintype.card V:ℝ)^ε ∧ ClassifiedReal E I (LargeAt E) ∧
        allowance b D (internalFactor D) ≤ T ∧
        β^(5/3:ℝ)*E ≤ ((b^3*(b^2*e):ℕ):ℝ) ∧
        (H.edgeSet.ncard:ℝ) ≤ (1+2*((2*K+internalK a:ℕ):ℝ))*E*(4^a*Fintype.card V) ∧
        (↑(2*radiusCost b D+T):ℝ) ≤ 129*β*(Fintype.card V:ℝ)^(29*ε) ∧
        (∀ qs, ∃ P N, Counted I T qs P N) ∧
        ∀ qs P N, Counted I T qs P N →
        (∀ c, (N c:ℝ)*(β^(5/3:ℝ)*E) ≤ Fintype.card V) ∧
        ∃ J : SimpleGraph V, J ≤ G ∧
          (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*4^a*Fintype.card V +
            (8*K:ℝ)*4^a*((Fintype.card V:ℝ)^(5/3:ℝ)/(β^(14/9:ℝ)*E)) ∧
          (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
          ((∀ p, p ∈ qs) → Spans G (H ⊔ J) (2*radiusCost b D+T)) := by
  obtain ⟨K,c⟩ := conjecture_cubes conj
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  refine ⟨a,K,ha,sl,?_⟩
  intro V inst G big β E hβ he
  have bp : 0 < β := by linarith
  have ep : 0 < E := by linarith
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) big
  obtain ⟨b,e,hb,pe,lb,ub,le,ue⟩ := round_scales hβ he
  obtain ⟨D,_,small,dil⟩ := choose_dilation hn ha
  obtain ⟨H,I,cl⟩ := real_sixteen (b := b) c G ha he le ue dil
  have room := threshold_real ha sl small (dil 2 big) hβ ub
  have bd := power_dilation ha hn sl small
  have threshold := quota_real hβ he lb le
  refine ⟨b,e,D,H,I,hb,pe,lb,ub,le,ue,bd,cl,room,threshold,?_,target_error pos hn hβ ub bd,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr I.size
    apply h.trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      show ((4:ℕ):ℝ)=4 by norm_num]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [mul_le_mul_of_nonneg_left ue (Nat.cast_nonneg (α := ℝ) (2*K+internalK a))])
      (by positivity)
  · intro qs
    obtain ⟨P,r⟩ := checks_exist I ⌊β*(Fintype.card V:ℝ)^(29*ε)⌋₊ hb qs
    exact ⟨P,count_iff.mp r⟩
  intro qs P N run
  constructor
  · intro v
    exact (mul_le_mul_of_nonneg_left threshold (Nat.cast_nonneg _)).trans
      (by exact_mod_cast run.payment hb (by positivity) room v)
  obtain ⟨J,sub,cost,exactJ,all⟩ := (count_iff.mpr ⟨N,run⟩).cost room c hb pe
  refine ⟨J,sub,cost.trans ?_,exactJ,all⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul (rpow_le_rpow bp.le lb (by norm_num)) le ep.le (by positivity)
end Better.Balls
