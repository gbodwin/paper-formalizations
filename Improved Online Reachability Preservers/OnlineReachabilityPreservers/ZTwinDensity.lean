import OnlineReachabilityPreservers.ZTwinCount

/-! Uniform positive density for the starting averages. Successful
pairs are selected inside the shells, with no condition on the cutoff
beyond the two-bridge rule. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Real Comparison Finset
variable {k t j : ℕ} {half : Bool}

theorem diagonal (h : Bound half k (2^t) (2^t) ((2:ℝ)^j)) :
    t ≤ 42*(4+j) := by
  have pos : 0 < (2:ℕ)^t := by positivity
  obtain ⟨B,full,d,_⟩ := full_exists pos pos k
  obtain ⟨paths,ss,free,e⟩ := full.1
  have ok : localOrderAdmissible half k paths := by
    cases half
    · exact free
    exact BridgeFree.halfFree free
  have b := pos.trans_le d
  have top := h _ le_rfl _ le_rfl pos pos paths ss ok
  unfold mass at e
  rw [e] at top
  have z := Real.log_le_log (Nat.cast_pos.mpr b) top
  have low := Comparison.Box.log_bound pos pos full (by decide : 0 < 1)
  rw [Comparison.Box.gain_eq,log_mul (by norm_num) (by positivity),
    show (8:ℝ)=2^3 by norm_num,log_pow] at low
  unfold weight root at z
  rw [← two_mul,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow (by positivity)] at z
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,log_pow] at z low
  suffices a : (t:ℝ) ≤ 42*(4+j) by exact_mod_cast a
  apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
  linarith only [z,low]

/-- For each additional bit required in both means, the bound loses
one shell. The witnesses use one eighth retention at the starting averages. -/
theorem density (half : Bool) (two : 2 ≤ k) (j t : ℕ) :
    t ≤ 42*(7+j+(wins half k (2^(3+j)) t).card) := by
  have high : 8 ≤ (2:ℕ)^(3+j) := by
    rw [pow_add]
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide))
  have a := account half two high t
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add] at a
  have b := diagonal a
  omega

theorem many (half : Bool) (two : 2 ≤ k) (j r : ℕ) :
    r ≤ (wins half k (2^(3+j)) (42*(7+j+r))).card := by
  have a := density half two j (42*(7+j+r))
  omega

end OnlineReachabilityPreservers.Twin
