import Spanning.OutHolm

namespace Spanning.Out
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K} {n c C : ℕ}

def request (n c C : ℕ) (ε : K) :=
  c*Nat.clog 2 n+2*C*⌈1/ε⌉₊

theorem request_ok (n c : ℕ) (cp : 0 < C) (ep : 0 < ε) :
    let d := request n c C ε
    0 < d ∧ c*Nat.clog 2 n ≤ d ∧ 2*C*n ≤ d*(⌊ε*n⌋₊+1) := by
  intro d
  have pos : 0 < ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (div_pos one_pos ep)
  have b : n ≤ ⌈1/ε⌉₊*(⌊ε*n⌋₊+1) := by
    have hi : ε*n ≤ (⌊ε*n⌋₊:K)+1 := (Nat.lt_floor_add_one _).le
    apply Nat.cast_le (α := K) |>.mp
    push_cast
    apply le_trans _ (mul_le_mul (Nat.le_ceil _) hi (by positivity) (by positivity))
    rw [← mul_assoc,one_div,inv_mul_cancel₀ ep.ne',one_mul]
  refine ⟨by unfold d request; positivity,Nat.le_add_right _ _,?_⟩
  apply le_trans (Nat.mul_le_mul_left (2*C) b)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem request_small (n c C : ℕ) (ep : 0 < ε) (es : ε ≤ 1) :
    (request n c C ε:K)*ε ≤ c*(Nat.clog 2 n:K)+4*C := by
  have upper := Nat.ceil_lt_add_one (div_pos one_pos ep).le
  have a : (⌈1/ε⌉₊:K)*ε ≤ 2 := by
    have q := mul_le_mul_of_nonneg_right upper.le ep.le
    rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul] at q
    linarith
  have u := mul_le_mul_of_nonneg_left es (by positivity : (0:K) ≤ c*(Nat.clog 2 n:K))
  have v := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := K) C)
  unfold request
  push_cast
  linarith

end Spanning.Out
