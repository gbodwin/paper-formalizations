import DirectedFlowCutGap.ShortListPrices

/-! A minimum-price oracle on allowed edges gives a short uniform
family whenever a comparator list exists. Its length grows by only
a logarithmic factor, and the target marginals by at most four. -/
namespace DirectedFlowCutGap.ShortListPlay

open scoped BigOperators NNRat
open RationalWeakFamily (edgeRounds edgeRounds_pos edge_floor_horizon_le)
open ShortListPrices (freq Witness must_fit affordable freq_le_one)

variable {E : Type} [DecidableEq E]

def Allowed (P : Finset E → Prop) (x : E → ℚ≥0) (T : ℕ) (X : Finset E) : Prop :=
  P X ∧ ∀ e ∈ X, (T : ℚ≥0)⁻¹ ≤ x e

def prices (x : E → ℚ≥0) (T : ℕ) (e : E) := max ((T : ℚ≥0)⁻¹) (min 1 (x e))

def rounds (T : ℕ) := edgeRounds T ((T : ℚ≥0)*T)

def play (x : E → ℚ≥0) (T : ℕ) (pick : (E → ℚ≥0) → Finset E) :=
  (RationalWeakFamily.run (prices x T) 1 ((2*(T : ℚ≥0))⁻¹) pick (rounds T)).cuts

theorem length (x : E → ℚ≥0) (T : ℕ) (pick : (E → ℚ≥0) → Finset E) :
    (play x T pick).length = rounds T := RationalWeakFamily.run_length ..

theorem allowed_of_witness {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ} {R : List (Finset E)}
    (h : Witness P x T R) {X : Finset E} (listed : X ∈ R) : Allowed P x T X :=
  ⟨h.valid X listed,fun _ he => must_fit h listed he⟩

variable [Fintype E]

theorem compare_cost {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ} {R : List (Finset E)}
    (h : Witness P x T R) (c : E → ℝ) (nonneg : ∀ e, 0 ≤ c e) :
    ∃ X, Allowed P x T X ∧ (∑ e ∈ X, c e) ≤ mwPotential (fun e => (prices x T e : ℝ)) c := by
  have fits (e : E) : freq R e ≤ (prices x T e : ℝ) := by
    rw [prices,NNRat.cast_max,NNRat.cast_min,NNRat.cast_one]
    exact (le_min (freq_le_one h.pos e) (h.bound e)).trans (le_max_right ..)
  obtain ⟨X,listed,cheap⟩ := affordable h.pos _ c nonneg fits
  exact ⟨X,allowed_of_witness h listed,cheap⟩

theorem play_spec {P : Finset E → Prop} {x : E → ℚ≥0} {T : ℕ} {R : List (Finset E)}
    (h : Witness P x T R) (card : Fintype.card E ≤ T*T)
    (pick : (E → ℚ≥0) → Finset E)
    (best : ∀ c Y, Allowed P x T Y →
      Allowed P x T (pick c) ∧ (∑ e ∈ pick c, c e) ≤ ∑ e ∈ Y, c e) :
    let L := play x T pick
    (∀ X ∈ L, Allowed P x T X) ∧ ∀ e, freq L e ≤ 4*(x e : ℝ) := by
  let u := prices x T
  let W := (T : ℚ≥0)*T
  have ht := h.pos.trans_le h.short
  have hp : 0 < (T : ℚ≥0) := Nat.cast_pos.mpr ht
  have mass : (∑ e, min 1 (x e)) ≤ 2*W := by
    calc
      _ ≤ ∑ _ : E, (1 : ℚ≥0) := Finset.sum_le_sum fun e _ => min_le_left ..
      _ = (Fintype.card E : ℚ≥0) := by simp
      _ ≤ W := by unfold W; exact_mod_cast card
      _ ≤ 2*W := by rw [two_mul]; exact le_add_of_nonneg_right zero_le
  have rational (c : E → ℚ≥0) :
      Allowed P x T (pick c) ∧ (∑ e ∈ pick c,c e) ≤ 1 * ∑ e,c e*u e := by
    obtain ⟨Y,legal,fee⟩ := compare_cost h (fun e => (c e : ℝ)) (fun _ => NNRat.cast_nonneg _)
    obtain ⟨ok,lower⟩ := best c Y legal
    refine ⟨ok,lower.trans ?_⟩
    rw [one_mul,← NNRat.cast_le (K:=ℝ)]
    simpa only [NNRat.cast_sum,NNRat.cast_mul,mwPotential,u] using fee
  have real (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
      ∃ X, Allowed P x T X ∧ (∑ e ∈ X,c e) ≤ ((1 : ℚ≥0) : ℝ) *
        mwPotential (fun e => (u e : ℝ)) c := by
    simpa only [NNRat.cast_one,one_mul,u] using compare_cost h c hc
  have scale (e : E) : (2*(T : ℚ≥0))⁻¹ ≤ u e * 1 := by
    rw [mul_one]
    exact (inv_anti₀ hp (by rw [two_mul]; exact le_add_of_nonneg_right zero_le :
      (T : ℚ≥0) ≤ 2*T)).trans (le_max_left ..)
  obtain ⟨valid,bound⟩ := RationalWeakFamily.run_spec u 1 ((2*(T : ℚ≥0))⁻¹) (Allowed P x T)
    pick (fun _ => (inv_pos.mpr hp).trans_le (le_max_left ..)) zero_lt_one (by positivity)
    scale rational real (rounds T) (edge_floor_horizon_le ht card _ W mass)
  refine ⟨valid,fun e => ?_⟩
  by_cases fits : (T : ℚ≥0)⁻¹ ≤ x e
  · have below : u e ≤ x e := max_le fits (min_le_right ..)
    rw [freq,length]
    have b := (div_le_iff₀ (Nat.cast_pos.mpr (edgeRounds_pos T W) : 0 < (rounds T : ℝ))).mpr (bound e)
    rw [NNRat.cast_one,mul_one] at b
    exact b.trans (mul_le_mul_of_nonneg_left (NNRat.cast_le.mpr below) (by norm_num))
  · have absent : (play x T pick).countP (fun X => decide (e ∈ X)) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun X listed present => fits ((valid X listed).2 e (of_decide_eq_true present))
    rw [freq,absent,Nat.cast_zero,zero_div]
    positivity

end DirectedFlowCutGap.ShortListPlay
