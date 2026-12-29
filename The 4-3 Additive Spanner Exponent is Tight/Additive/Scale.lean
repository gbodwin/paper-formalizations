import Additive.Size

namespace AdditiveLB
open Box
/-- Graph and code lower bounds at specified finite budgets. -/
def Hard (W : Type) (size err : ℝ) : Prop :=
  (∃ G : SimpleGraph W, ∀ H : SimpleGraph W, H ≤ G → (Nat.card H.edgeSet : ℝ) ≤ size →
    ∃ x y, ∃ d g : ℕ, G.edist x y = ↑d ∧ ↑(d+g) ≤ H.edist x y ∧ err < (g : ℝ)) ∧
  (∀ b : ℕ, (b : ℝ) ≤ size →
    ∀ (encode : SimpleGraph W → Bits b) (decode : Bits b → W → W → Option ℝ),
      ∃ G, ¬ Accurate G (decode (encode G)) err)

theorem hard {V P : Type} [Fintype V] [Fintype P] {k : ℕ} (B : Base V P k)
    (hk : 0 < k) (size err : ℝ) (hs : size < ↑(Fintype.card P ^ 2))
    (he : 2*err < (k : ℝ)) : Hard (Node V P k) size err := by
  have g : (k : ℝ) ≤ ((2*k-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2*k-1 by omega)
  constructor
  · refine ⟨graph B Set.univ,fun H sub small ↦ ?_⟩
    have t : Nat.card H.edgeSet < Nat.card P ^ 2 := by
      rw [Nat.card_eq_fintype_card (α := P)]
      exact_mod_cast small.trans_lt hs
    obtain ⟨x,y,l,u⟩ := spanner B hk H sub t
    obtain ⟨w,hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt l (ENat.natCast_lt_top _)).ne
    rw [← hw,ENat.natCast_le_natCast] at l
    refine ⟨x,y,w.length,2*k-1,hw.symm,?_,by linarith⟩
    exact le_trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right l _)) u
  · intro b hb encode decode
    by_contra! ok
    have t := bits_lower B hk b encode decode err (he.trans_le g) ok
    have h : b < Fintype.card P ^ 2 := by exact_mod_cast hb.trans_lt hs
    omega

/-- Eventually beats any fixed multiplier. Negative requested exponents
are handled by comparison with zero. -/
theorem threshold (C e : ℝ) (l z : ℕ) (hc : 0 ≤ C) (hz : 0 < z)
    (h : (l : ℝ)*e < z) :
    ∃ t₀ : ℕ, ∀ t N : ℕ, t₀ ≤ t → 1 ≤ N → N ≤ t^l →
      C*(N : ℝ)^e < ↑(t^z : ℕ) := by
  let u := max e 0
  have he : (l : ℝ)*u < z := by
    unfold u
    rcases le_total e 0 with hn|hp
    · rw [max_eq_right hn,mul_zero]
      exact_mod_cast hz
    · rwa [max_eq_left hp]
  let s : ℝ := z - (l : ℝ)*u
  have hpos : 0 < s := sub_pos.mpr he
  obtain ⟨t₀,ht⟩ := exists_nat_gt (C ^ s⁻¹)
  refine ⟨t₀,fun t N ht' hn hN ↦ ?_⟩
  have hct : C ^ s⁻¹ < (t : ℝ) := ht.trans_le (by exact_mod_cast ht')
  have htp := (Real.rpow_nonneg hc (s⁻¹)).trans_lt hct
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hc _) hct hpos
  rw [Real.rpow_inv_rpow hc hpos.ne'] at hh
  have nn : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have tu : (N : ℝ)^e ≤ (t : ℝ)^((l : ℝ)*u) := by
    rw [Real.rpow_natCast_mul htp.le]
    exact (Real.rpow_le_rpow_of_exponent_le nn (le_max_left e 0)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (le_max_right _ _))
  calc
    _ ≤ C*(t : ℝ)^((l : ℝ)*u) := mul_le_mul_of_nonneg_left tu hc
    _ < (t : ℝ)^s*(t : ℝ)^((l : ℝ)*u) := mul_lt_mul_of_pos_right hh (by positivity)
    _ = _ := by rw [← Real.rpow_add htp, show s + (l : ℝ)*u = z by unfold s; ring,
                    Real.rpow_natCast,Nat.cast_pow]

/-- A fixed shape of the construction works for every size and error constant,
once the scale t is large enough. -/
def Family (s e : ℝ) : Prop :=
  ∃ W : ℕ → Type, ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∃ t₀ : ℕ, ∀ t ≥ t₀,
    Finite (W t) ∧ t ≤ Nat.card (W t) ∧
      Hard (W t) (C * (Nat.card (W t) : ℝ)^s) (D * (Nat.card (W t) : ℝ)^e)

theorem scales (d a b : ℕ) (ha : 0 < a) (hp : 0 < power d a b) (s e : ℝ)
    (hs : (total d a b : ℝ)*s < power d a b) (he : (total d a b : ℝ)*e < a) :
    Family s e := by
  refine ⟨Space d a b, fun C D hc hd ↦ ?_⟩
  obtain ⟨i,hi⟩ := threshold C s _ _ hc hp hs
  obtain ⟨j,hj⟩ := threshold (2*D) e _ _ (by positivity) ha he
  refine ⟨i+j+coeff d+1,fun t ht ↦ ?_⟩
  obtain ⟨lo,up⟩ := space_bounds d a b t ha (by omega)
  have hk : 0 < t^a := pow_pos (by omega) _
  rw [Nat.card_eq_fintype_card]
  refine ⟨inferInstance,lo,hard (build d (t^a) (t^b) hk) hk _ _ ?_ ?_⟩
  · have h := hi t _ (by omega) (by omega) up
    rw [← tags] at h
    exact_mod_cast h
  · rw [← mul_assoc]
    exact hj t _ (by omega) (by omega) up
end AdditiveLB
