import Spanning.Envelope

/-! No accuracy smaller than 1/(n+1) affects the set of allowed
integer edge counts. This bounds counters even for very small ε. -/
namespace Spanning.Sampling.Machine
open State
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {ε : K}

def resolution (ε : K) (n : ℕ) := max ε (1/((n:K)+1))

omit [FloorSemiring K] in
theorem resolution_range (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    0 < resolution ε n ∧ resolution ε n < 1 := by
  have p : (0:K) < n := by exact_mod_cast (show 0 < n by omega)
  have t : (0:K) < n+1 := add_pos p zero_lt_one
  refine ⟨ep.trans_le (le_max_left ..),max_lt es ?_⟩
  rw [div_lt_iff₀ t,one_mul]
  exact lt_add_of_pos_left _ p

omit [FloorSemiring K] in
theorem resolution_size (ep : 0 < ε) (m n : ℕ) :
    (m:K) ≤ (1+resolution ε n)*n ↔ (m:K) ≤ (1+ε)*n := by
  constructor
  · intro h
    by_cases b : 1/((n:K)+1) ≤ ε
    · rwa [resolution,max_eq_left b] at h
    rw [resolution,max_eq_right (le_of_not_ge b),add_mul,one_mul,one_div,
      ← div_eq_inv_mul] at h
    have pos : (0:K) < n+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have small : (n:K) / (n+1) < 1 := by
      rw [div_lt_iff₀ pos,one_mul]
      exact lt_add_one _
    have z : (m:K) < (n:K)+1 := h.trans_lt (by gcongr)
    have d : m < n+1 := by exact_mod_cast z
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ d)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right ep.le))
  · exact fun h => h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (le_max_left ..) _) (Nat.cast_nonneg _))

theorem counter_limit (ep : 0 < ε) (n L : ℕ) :
    factor (resolution ε n) L ≤ L*(n+1) := by
  have pos : (0:K) < n+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (ep.trans_le (le_max_left ..) : 0 < resolution ε n)]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ε (1/((n:K)+1)))
    (mul_nonneg (Nat.cast_nonneg _) pos.le))
  rw [mul_assoc,mul_one_div,div_self pos.ne',mul_one]

omit [FloorSemiring K] in
theorem resolution_event (I : Input n) (ep : 0 < ε) (D U : ℕ) :
    (fun x => ¬goodOutput I (resolution ε n) D U x) =
      (fun x => ¬goodOutput I ε D U x) := by
  funext x
  simp only [goodOutput,resolution_size ep]

end Spanning.Sampling.Machine
