import History.Power
namespace History
variable {K R Q n m : ℕ} {x y : ℝ}

structure Fit (K R n : ℕ) (x : ℝ) : Prop where
  lo : ((K*n : ℕ) : ℝ) ≤ x
  hi : x ≤ ((R*n : ℕ) : ℝ)

lemma Fit.mul (p : Fit K R n x) (q : Fit K Q m y) (h : 0 < K) :
    Fit K (R*Q) (n*m) (x*y) := by
  have pos := (Nat.cast_nonneg (α:=ℝ) _).trans p.lo
  constructor
  · apply le_trans _ (mul_le_mul p.lo q.lo (by positivity) pos)
    norm_cast
    exact (Nat.le_mul_of_pos_left _ h).trans_eq (by ring)
  · apply (mul_le_mul p.hi q.hi ((Nat.cast_nonneg _).trans q.lo) (by positivity)).trans
    exact le_of_eq (by push_cast; ring)

lemma Fit.pow (p : Fit K R n x) (h : 0 < K) {i : ℕ} (hi : 0 < i) :
    Fit K (R^i) (n^i) (x^i) := by
  have pos := (Nat.cast_nonneg (α:=ℝ) _).trans p.lo
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) p.lo i)
    norm_cast
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right h hi)
  · exact (pow_le_pow_left₀ pos p.hi i).trans_eq (by push_cast; ring)

lemma fit_floor {l : ℝ} (hl : 0 < l) (h : 0 < K) {cut : ℕ} (hc : 0 < cut) :
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → ∃ L ≥ cut, Fit K (2*K) L ((N:ℝ)^l) := by
  obtain ⟨N₀,b⟩ := exists_nat_gt (((cut:ℝ)*K)^l⁻¹)
  refine ⟨N₀,?_⟩
  intro N hN
  have lb : (cut:ℝ)*K ≤ (N:ℝ)^l := by
    have y := Real.rpow_le_rpow (by positivity) (b.le.trans (show (N₀:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)) hl.le
    rwa [Real.rpow_inv_rpow (by positivity) hl.ne'] at y
  let x := (N:ℝ)^l/K
  have a : cut ≤ ⌊x⌋₊ := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (K:ℝ))).mpr lb)
  refine ⟨⌊x⌋₊,a,?_,?_⟩
  · have l' : (⌊x⌋₊:ℝ) ≤ (N:ℝ)^l/K := Nat.floor_le (by positivity)
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp l'
  · have e : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ from hc.trans_le a)
    have e' : (N:ℝ)^l/K ≤ 2*⌊x⌋₊ := by change x ≤ _; linarith [Nat.lt_floor_add_one x]
    push_cast
    exact ((div_le_iff₀ (by positivity)).mp e').trans_eq (by ring)
end History
