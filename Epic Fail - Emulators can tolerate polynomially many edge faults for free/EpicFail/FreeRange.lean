import EpicFail.Boundary

/-! The quantified implications following Theorems 1.6 and 1.7 and
the bounds stated in the discussion of Question 1.9. -/
noncomputable section
namespace EpicFail.Rates
open Review

/-- Uniform size guarantee for every input on n vertices. -/
def Fits (k n f : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V),
      ∃ H, ∃ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht w f (2*k-1) ∧
        (H.card : ℝ) ≤ C * (n : ℝ)^(1+1/(k : ℝ))

/-- Integer multipliers suffice since they dominate arbitrary positive real
constants. C and the threshold may depend on k, the exponent and K. -/
def FreeAt (k : ℕ) (c : ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, ∀ f : ℕ, (f : ℝ) ≤ K * (n : ℝ)^c → Fits k n f C

variable {k n f : ℕ} {C c : ℝ}

theorem necessary (hn : 2 ≤ n) (bound : Fits k n f C) :
    (↑(min f (n-1)) : ℝ) ≤ 8*C*(n : ℝ)^(1/(k : ℝ)) := by
  obtain ⟨E,hs,_,cap⟩ := lower_all n f hn
  obtain ⟨H,ht,eft,size⟩ := bound (Fin n) (Fintype.card_fin n) E hs Short.unit
  have lo : (n : ℝ)*↑(min f (n-1)) ≤ 8*(H.card : ℝ) := by
    exact_mod_cast (cap _ H ((walk_iff _ _).mp eft)).2
  have pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_left _ pos
  rw [Real.rpow_add pos,Real.rpow_one] at size
  exact lo.trans ((mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 8)).trans
    (by apply le_of_eq; ring))

theorem bounded_three (hn : 2 ≤ n) (hf : f < n) (bound : Fits 2 n f C) :
    (f : ℝ) ≤ (272*C)^2 := by
  by_cases zero : f = 0
  · rw [zero,Nat.cast_zero]; exact sq_nonneg _
  obtain ⟨V,i,j,sz,E,hs,lb⟩ := one_six_lower n f hn (by omega) hf
  obtain ⟨H,ht,eft,size⟩ := bound V sz E hs Short.unit
  have h := (lb H ht eft).trans (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 272))
  norm_num at h
  rw [← mul_assoc,mul_comm (272*C)] at h
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hpos _)
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg f),show (1/2:ℝ)*↑(2:ℕ)=1 by norm_num,
    Real.rpow_one] at b
  exact b

theorem odd_free (odd : _root_.Odd k) : FreeAt k (2/((k:ℝ)*(k+1))) := by
  intro K hK
  refine ⟨↑(2*Odd.constant (k/2)*K : ℕ),0,by positivity,?_⟩
  intro n _ f small V i j sz E hs w
  subst n
  obtain ⟨H,_,ht,p,q⟩ := one_five E hs w odd hK small
  exact ⟨H,ht,p,q⟩

theorem five_free : FreeAt 3 (2/9) := by
  intro K hK
  refine ⟨96*K,0,by positivity,?_⟩
  intro n _ f small V i j sz E hs w
  subst n
  obtain ⟨H,_,ht,p,q⟩ := one_three E hs w hK small
  exact ⟨H,ht,p,by norm_num; exact q⟩

/-- Stretch one has a quadratic baseline, so every exponent works. -/
theorem one_free (a : ℝ) : FreeAt 1 a := by
  intro K _
  refine ⟨1,0,by norm_num,?_⟩
  intro n _ f _ V i j sz E hs w
  subst n
  obtain ⟨H,sub,p,_⟩ := greedy_certificate E w f 1 (by decide)
  refine ⟨H,fun x h => hs x (sub h),(walk_iff _ _).mpr p,?_⟩
  rw [Nat.cast_one,div_one,one_mul,show (1:ℝ)+1=↑(2:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast Two.simple_size H

/-- Pick a budget in the sublinear range contradicting any given
power bound with strictly smaller exponent. -/
theorem overshoot {b : ℝ} (hb : 0 ≤ b) (low : b < 1) (lt : b < c)
    (D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ ∃ f : ℕ, f < n ∧ (f : ℝ) ≤ (n : ℝ)^c ∧
      D*(n : ℝ)^b < f := by
  let a := (b + min c 1) / 2
  have ab : b < a := by unfold a; linarith [lt_min lt low]
  have ac : a ≤ c := by unfold a; linarith [min_le_left c (1:ℝ)]
  have ao : a < 1 := by unfold a; linarith [min_le_right c (1:ℝ)]
  obtain ⟨m,hm⟩ := exists_nat_gt ((D+1)^((a-b)⁻¹))
  let z := N+m+2
  have hz : 1 < (z:ℝ) := by exact_mod_cast (show 1 < z by unfold z; omega)
  have pos : (0:ℝ) < z := by linarith
  have big : D+1 < (z:ℝ)^(a-b) := by
    have step := Real.rpow_lt_rpow (by positivity)
      (hm.trans_le (show (m:ℝ) ≤ z by exact_mod_cast (show m ≤ z by unfold z; omega))) (sub_pos.mpr ab)
    rwa [Real.rpow_inv_rpow (by positivity) (sub_pos.mpr ab).ne'] at step
  refine ⟨z,by unfold z; omega,by unfold z; omega,⌊(z:ℝ)^a⌋₊,?_,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt hz ao
  · exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hz.le ac)
  · have h := mul_lt_mul_of_pos_right big (Real.rpow_pos_of_pos pos b)
    rw [← Real.rpow_add pos,sub_add_cancel] at h
    have le : (1:ℝ) ≤ (z:ℝ)^b := by
      simpa using Real.rpow_le_rpow_of_exponent_le hz.le hb
    linarith [Nat.lt_floor_add_one ((z:ℝ)^a)]

theorem ceiling (hk : 2 ≤ k) (free : FreeAt k c) : c ≤ 1/(k:ℝ) := by
  by_contra! bad
  obtain ⟨C,N,hC,p⟩ := free 1 le_rfl
  have big : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨n,hN,hn,f,hf,small,large⟩ := overshoot (by positivity)
    ((div_lt_one (by linarith : (0:ℝ) < k)).mpr big) bad (8*C) (by positivity) N
  have cap := necessary hn (p n hN f (by simpa using small))
  rw [min_eq_left (show f ≤ n-1 by omega)] at cap
  exact large.not_ge cap

theorem three_ceiling (free : FreeAt 2 c) : c ≤ 0 := by
  by_contra! bad
  obtain ⟨C,N,_,p⟩ := free 1 le_rfl
  obtain ⟨n,hN,hn,f,hf,small,large⟩ := overshoot le_rfl zero_lt_one bad
    ((272*C)^2) (sq_nonneg _) N
  rw [Real.rpow_zero,mul_one] at large
  exact large.not_ge (bounded_three hn hf (p n hN f (by simpa using small)))

def threshold (k : ℕ) := sSup {a : ℝ | FreeAt k a}

theorem sandwich (hk : 2 ≤ k) (free : FreeAt k c) :
    c ≤ threshold k ∧ threshold k ≤ 1/(k:ℝ) := by
  have h : ∀ a ∈ {b : ℝ | FreeAt k b}, a ≤ 1/(k:ℝ) := fun _ ha => ceiling hk ha
  exact ⟨le_csSup (s := {b : ℝ | FreeAt k b}) ⟨_,h⟩ free,csSup_le ⟨c,free⟩ h⟩

theorem odd_range (hk : 3 ≤ k) (odd : _root_.Odd k) :
    2/((k:ℝ)*(k+1)) ≤ threshold k ∧ threshold k ≤ 1/(k:ℝ) :=
  sandwich (by omega) (odd_free odd)

theorem five_range : 2/9 ≤ threshold 3 ∧ threshold 3 ≤ 1/3 := by
  simpa using sandwich (by decide) five_free

end EpicFail.Rates
