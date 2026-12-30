import Endpoints35
import System13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Endpoints35

/-- The actual graph recurrence has zero level-one eligibility margin. -/
theorem realized (l : ℕ) : Recurs l (incomplete l 1 0) (complete l 1 0) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simp [complete,incomplete,extra]
  · intro i
    simp [incomplete,margin]
  · intro i
    simp [complete,extra]

variable {l : ℕ} {I C : ℕ → ℕ}

/-- The two simultaneous bounds at every larger integer scale, after
multiplication by l-3. The slope estimate has one extra factor l to
avoid a negative exponent at index zero. -/
theorem large (h : Recurs l I C) (hl : 4 ≤ l) (i : ℕ) :
    (l-3)*I i ≤ l*l^i ∧
    (l-3)*C i ≤ 4*l*l^i ∧
    l*(l-3)*C i ≤ (4*l*i+2*(l-3))*l^i := by
  obtain ⟨a,b,c,f,g⟩ := h
  induction i with
  | zero => simp [a,b]
  | succ i ih =>
    obtain ⟨hi,hc,hs⟩ := ih
    rw [f,pow_succ]
    constructor
    · have e := congrArg (fun t => t*l^i*l) (show l-3+3=l by omega)
      linarith only [e,hi]
    cases i with
    | zero =>
      rw [c,pow_zero,one_mul]
      constructor
      · nlinarith [Nat.sub_le l 3]
      · nlinarith [Nat.mul_le_mul_left l (Nat.sub_le l 3)]
    | succ i =>
      have e := congrArg (fun t => t*l*l^(i+1)) (show l-1+1=l by omega)
      have lt := Nat.mul_le_mul_right ((l-3)*C (i+1)) (Nat.sub_le l 1)
      have u := Nat.mul_le_mul_left l hi
      have v := Nat.mul_le_mul_left l hs
      have w := Nat.mul_le_mul_left l hc
      have x := Nat.mul_le_mul_left (l-1) hc
      have y := Nat.mul_le_mul_left l lt
      rw [g]
      rcases max_choice (l*C (i+1)) ((l-1)*C (i+1)+4*I (i+1)) with h|h <;>
        rw [h] <;> constructor <;>
        linarith only [e,hi,u,v,w,x,y,Nat.zero_le (l*l*l^(i+1))]

/-- The corrected Lemma 3.5 in unshifted form, including its minimum of
two upper estimates. The maximum in the recurrence is essential here. -/
theorem both (h : Recurs l I C) (hl : 4 ≤ l) (i : ℕ) :
    (l-3)*I (i+1) ≤ l*l^(i+1) ∧
    (l-3)*C (i+1) ≤ min (4*l*l^(i+1)) ((4*l*(i+1)+2*(l-3))*l^i) := by
  obtain ⟨a,b,c⟩ := large h hl (i+1)
  refine ⟨a,le_min b ?_⟩
  rw [pow_succ] at c
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
  linarith only [c]

/-- Dependence of the incomplete bound on the cluster radius. -/
theorem shift (l i γ : ℕ) :
    incomplete l (γ+1) 0 i = incomplete l 1 0 i + γ*3^i := by
  induction i with
  | zero => simp [incomplete,Nat.add_comm]
  | succ i ih =>
    rw [incomplete,incomplete,ih,pow_succ]
    ring

theorem excess (l i γ : ℕ) (hi : 1 ≤ i) :
    incomplete l (γ+1) 0 i - l^i ≤ (γ+1)*(incomplete l 1 0 i - l^i) := by
  cases i with
  | zero => omega
  | succ j =>
    clear hi
    have t : 3^j ≤ incomplete l 1 0 j := by
      induction j with
      | zero => simp [incomplete]
      | succ j ih => rw [incomplete,pow_succ]; omega
    have v : 3^(j+1)+l^(j+1) ≤ incomplete l 1 0 (j+1) := by
      rw [incomplete,pow_succ 3]
      omega
    rw [shift,Nat.add_mul,one_mul]
    have := Nat.mul_le_mul_left γ (show 3^(j+1) ≤ incomplete l 1 0 (j+1)-l^(j+1) by omega)
    omega
end Endpoints35
