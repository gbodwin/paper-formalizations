import Spanning.RankTransfer

namespace Spanning.Shuffle
open Color Finset Random Prepare
variable {n D C r w : ℕ}

theorem error_budget (hn : 1 < n) (k : ℕ) :
    1/((n^22:ℕ):ℚ) + ((n*min k n+n:ℕ):ℚ)/2^(25*Nat.clog 2 n) ≤ 1/((n^21:ℕ):ℚ) := by
  have q : n^22*(n*min k n+n) ≤ 2^(25*Nat.clog 2 n) := by
    apply le_trans _ (failure_factor hn)
    apply Nat.mul_le_mul_left
    have b := Nat.mul_le_mul_left n (min_le_right k n)
    rw [pow_two]
    omega
  have a : (0:ℚ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  push_cast
  have e : ((n:ℚ)*min (k:ℚ) n+n)/2^(25*Nat.clog 2 n) ≤ 1/(n:ℚ)^22 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast q
  apply le_trans (add_le_add_right e _)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (n:ℚ) 21,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (1:ℚ)+1 ≤ n) (by positivity)

open Classical in
theorem ideal_loss (I : Input n) (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg I.graph v) (upper : ∀ v, deg I.graph v ≤ C*D) :
    expectation (domain I D) (fun z =>
        penalty I m D C r (some (truncate (samples n C r) z))) ≤ 1/((n^22:ℕ):ℚ) := by
  obtain ⟨live,dec,tail⟩ := regular_entries I m hn dp cp rp b lower upper
  refine indicator live _ (Nat.pow_pos (Nat.zero_lt_of_lt hn)) _ _ tail ?_
  intro p hp
  obtain ⟨x,y⟩ := dec p hp
  rw [penalty]
  simp only [truncate_good]
  simp only [Good,x,y,true_and]

end Spanning.Shuffle
