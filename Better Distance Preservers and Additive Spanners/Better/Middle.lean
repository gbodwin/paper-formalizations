import Better.RealBounds

namespace Better.Balls
universe u

/-- Restricted local replacement at the balanced scale Q = b E.
Only dense lists of reachable tickets on clusters of comparable volume,
and only parameters strictly separated from the two end regimes. -/
def Middle (K L : ℕ) : Prop :=
  ∀ b E : ℕ, L < E → L*E < b^2 →
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)),
    (∀ q ∈ P, G.Reachable q.1 q.2) →
    P.card^2 ≤ Fintype.card V * E^3 →
    P.card ≤ (b*E)^2 →
    P.card*b^3 ≤ 8*Fintype.card V*(b*E) →
    (b*E)^2 ≤ 4*P.card →
    b^4*E ≤ 16*Fintype.card V →
    Fintype.card V ≤ 8*b^4*E →
    ∃ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard ≤ K*E*Fintype.card V

theorem middle_of_conjecture {K : ℕ} (c : Conjecture.{u} K) (L : ℕ) :
    Middle.{u} (2*K) L := by
  intro b E he _ V inst G P _ hp cap _ _ _ _
  exact budget_of_conjecture (b := b) c (by omega : 0 < E) G P hp (by rwa [mul_pow] at cap)

theorem middle_round (m p : ℕ) (hm : 0 < m) :
    ∃ E b : ℕ, 0 < E ∧ 0 < b ∧ p^2 ≤ m*E^3 ∧ p ≤ (b*E)^2 ∧
      (1 < E → m*E^3 ≤ 8*p^2) ∧ (1 < b → (b*E)^2 ≤ 4*p) := by
  have e : ∃ E : ℕ, 0 < E ∧ p^2 ≤ m*E^3 := by
    refine ⟨p+1,by omega,?_⟩
    exact ((Nat.pow_le_pow_left (Nat.le_succ p) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans
      (Nat.le_mul_of_pos_left _ hm)
  let E := Nat.find e
  obtain ⟨he,hp⟩ : 0 < E ∧ p^2 ≤ m*E^3 := Nat.find_spec e
  have w : ∃ b : ℕ, 0 < b ∧ p ≤ (b*E)^2 :=
    ⟨p+1,by omega,((Nat.le_succ p).trans (Nat.le_mul_of_pos_right _ he)).trans
      (Nat.le_self_pow (by decide) _)⟩
  let b := Nat.find w
  obtain ⟨hb,hq⟩ : 0 < b ∧ p ≤ (b*E)^2 := Nat.find_spec w
  refine ⟨E,b,he,hb,hp,hq,?_,?_⟩
  · intro h
    have prev : m*(E-1)^3 ≤ p^2 := by
      by_contra! bad
      exact Nat.find_min e (show E-1 < E by omega) ⟨by omega,bad.le⟩
    calc
      _ ≤ m*(2*(E-1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8*(m*(E-1)^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ prev
  · intro h
    have prev : ((b-1)*E)^2 ≤ p := by
      by_contra! bad
      exact Nat.find_min w (show b-1 < b by omega) ⟨by omega,bad.le⟩
    calc
      _ ≤ (2*(b-1)*E)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = 4*((b-1)*E)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ prev

theorem middle_volume {m p b E : ℕ} (he : 0 < E) (hp : p^2 ≤ m*E^3)
    (cap : p ≤ (b*E)^2) (lo : m*E^3 ≤ 8*p^2) (hi : (b*E)^2 ≤ 4*p) :
    p*b^3 ≤ 8*m*(b*E) ∧ b^4*E ≤ 16*m ∧ m ≤ 8*b^4*E := by
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos he 2)
    calc
      _ = p*b*(b*E)^2 := by ring
      _ ≤ p*b*(4*p) := Nat.mul_le_mul_left _ hi
      _ = 4*b*p^2 := by ring
      _ ≤ 4*b*(m*E^3) := Nat.mul_le_mul_left _ hp
      _ = 4*(m*(b*E)*E^2) := by ring
      _ ≤ 8*(m*(b*E)*E^2) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos he 3)
    calc
      _ = ((b*E)^2)^2 := by ring
      _ ≤ (4*p)^2 := Nat.pow_le_pow_left hi _
      _ = 16*p^2 := by ring
      _ ≤ 16*(m*E^3) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos he 3)
    exact lo.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)).trans
      (by ring_nf; exact le_rfl))

def localK (K L : ℕ) := K + (1+L^3) + 36*(1+L)

theorem middle_price {K L : ℕ} (charge : Middle.{u} K L) (hl : 0 < L)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V))
    (connected : ∀ q ∈ P, G.Reachable q.1 q.2) (hm : 0 < Fintype.card V) :
    ∃ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard^3 ≤ (2*localK K L)^3*
        ((Fintype.card V)^3+(Fintype.card V)^2*P.card^2) := by
  let m := Fintype.card V
  let p := P.card
  let C := localK K L
  obtain ⟨E,b,he,_,hp,cap,lo,hi⟩ := middle_round m p hm
  have buy : ∃ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard ≤ C*E*m := by
    rcases le_or_gt E L with e|e
    · obtain ⟨H,sub,eq,cnt⟩ := small_pairs G P
      refine ⟨H,sub,eq,cnt.trans ?_⟩
      calc
        _ ≤ m + m*L^3 := Nat.add_le_add_left (hp.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 3))) _
        _ = (1+L^3)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ((show 1+L^3 ≤ C by unfold C localK; omega).trans
          (Nat.le_mul_of_pos_right _ he))
    rcases le_or_gt (b^2) (L*E) with high|high
    · obtain ⟨H,sub,eq,cnt⟩ := budget_high high G P hp (by rwa [← mul_pow])
      exact ⟨H,sub,eq,cnt.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show 36*(1+L) ≤ C by unfold C localK; omega)))⟩
    have big : 1 < b := by
      have : 1 < b^2 := lt_of_le_of_lt (Nat.mul_pos hl he) high
      by_contra! bad
      exact this.not_ge ((Nat.pow_le_pow_left bad 2).trans (by decide))
    obtain ⟨linear,vol,vol'⟩ := middle_volume he hp cap (lo (by omega)) (hi big)
    obtain ⟨H,sub,eq,cnt⟩ := charge b E e high G P connected hp cap linear (hi big) vol vol'
    exact ⟨H,sub,eq,cnt.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show K ≤ C by unfold C localK; omega)))⟩
  obtain ⟨H,sub,eq,cnt⟩ := buy
  have coef : m*E^3 ≤ 8*(m+p^2) := by
    rcases eq_or_lt_of_le (show 1 ≤ E from he) with h|h
    · rw [← h,one_pow,mul_one]; omega
    exact (lo h).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  refine ⟨H,sub,eq,(Nat.pow_le_pow_left cnt 3).trans ?_⟩
  calc
    _ = C^3*m^2*(m*E^3) := by ring
    _ ≤ C^3*m^2*(8*(m+p^2)) := Nat.mul_le_mul_left _ coef
    _ = (2*C)^3*(m^3+m^2*p^2) := by ring

theorem middle_cubes {K L : ℕ} (charge : Middle.{u} K L) (hl : 0 < L) :
    Conjecture.{u} (2*localK K L) := by
  classical
  intro V inst G P
  by_cases hm : 0 < Fintype.card V
  · let R := P.filter fun q => G.Reachable q.1 q.2
    obtain ⟨H,sub,eq,cnt⟩ := middle_price charge hl G R
      (fun q h => (Finset.mem_filter.mp h).2) hm
    have cr : R.card ≤ P.card := Finset.card_filter_le _ _
    refine ⟨H,sub,?_,cnt.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cr 2)) _))⟩
    intro q h
    by_cases r : G.Reachable q.1 q.2
    · exact eq q (Finset.mem_filter.mpr ⟨h,r⟩)
    apply le_antisymm _ (SimpleGraph.edist_anti sub)
    rw [SimpleGraph.edist_eq_top_of_not_reachable r]
    exact le_top
  refine ⟨G,le_rfl,fun _ _ => rfl,?_⟩
  have zero : G.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero ((edge_limit G).trans
    (by simp [Nat.eq_zero_of_not_pos hm]))
  simp [zero]

theorem real_of_cubes {K : ℕ} (c : Conjecture.{u} K) : PreserverConjecture.{u} := by
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro V inst G P
  obtain ⟨H,le,eq,cnt⟩ := c G P
  let m := (Fintype.card V:ℝ)
  let p := (P.card:ℝ)
  let x := m^(2/3:ℝ)*p^(2/3:ℝ)
  have cube : x^3 = m^2*p^2 := by
    unfold x
    rw [mul_pow,two_thirds (by unfold m; positivity),two_thirds (by unfold p; positivity)]
  have m0 : 0 ≤ m := by unfold m; positivity
  have x0 : 0 ≤ x := by unfold x m p; positivity
  have bound : m^3+m^2*p^2 ≤ (x+m)^3 := by
    rw [← cube]
    nlinarith only [show 0 ≤ x^2*m by positivity,show 0 ≤ x*m^2 by positivity]
  have realcnt : (H.edgeSet.ncard:ℝ)^3 ≤ (K:ℝ)^3*(m^3+m^2*p^2) := by
    unfold m p
    exact_mod_cast cnt
  refine ⟨H,le,eq,?_⟩
  change (H.edgeSet.ncard:ℝ) ≤ ((K:ℝ)+1)*(x+m)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  exact realcnt.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    bound (by unfold p; positivity) (by positivity))

theorem middle_iff (L : ℕ) (hl : 0 < L) :
    (∃ K, Middle.{u} K L) ↔ PreserverConjecture.{u} := by
  constructor
  · rintro ⟨K,h⟩
    exact real_of_cubes (middle_cubes h hl)
  intro h
  obtain ⟨K,c⟩ := conjecture_cubes h
  exact ⟨_,middle_of_conjecture c L⟩
end Better.Balls
