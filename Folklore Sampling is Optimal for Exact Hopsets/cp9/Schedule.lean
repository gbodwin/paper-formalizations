import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BH
open Finset

def step : ℕ → ℕ → ℕ → ℕ
| 0, _, d => d
| k+1, i, d => (step k (i/2) d + i%2)/2

def shift : ℕ → ℕ → ℕ
| 0, _ => 0
| k+1, i => shift k (i/2) + (i%2)*2^k

def cost (k i x : ℕ) : ℤ :=
  (↑(2^k:ℕ):ℤ)*x^2 + ((↑(2^k:ℕ):ℤ)-1-2*(shift k i))*x

theorem bounds (k i d : ℕ) :
    2^k * step k i d ≤ d + shift k i ∧ d + shift k i < 2^k * (step k i d + 1) := by
  induction k generalizing i with
  | zero => simp [step,shift]
  | succ k ih =>
    simp only [step,shift,pow_succ]
    specialize ih (i/2)
    let x := step k (i/2) d + i%2
    have h1 := Nat.mul_le_mul_left (2^k) (show 2*(x/2) ≤ x by omega)
    have h2 := Nat.mul_le_mul_left (2^k) (show x+1 ≤ 2*(x/2+1) by omega)
    unfold x at h1 h2
    constructor <;> linarith

theorem slope (k i d x : ℕ) :
    let a := step k i d
    |(x:ℤ)-a| ≤ cost k i x - cost k i a - 2 * d * (x - (a:ℤ)) := by
  let a := step k i d
  let L : ℤ := ↑(2^k:ℕ)
  have hL : 0 ≤ L := Int.natCast_nonneg _
  have hl : L*a ≤ (d:ℤ)+shift k i := by unfold L a; exact_mod_cast (bounds k i d).1
  have hu : (d:ℤ)+shift k i + 1 ≤ L*(a+1) := by
    unfold L a
    exact_mod_cast Nat.succ_le_of_lt (bounds k i d).2
  dsimp only [cost]
  by_cases h : (x:ℤ) = a
  · rw [h]; change |(a:ℤ)-a| ≤ _; simp [a]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [abs_of_nonpos (by change (x:ℤ)-a ≤ 0; omega)]
    linarith only [mul_le_mul_of_nonneg_left hl (show (0:ℤ) ≤ a-x by omega),
      mul_nonneg hL (mul_nonneg (show (0:ℤ) ≤ a-x by omega) (show (0:ℤ) ≤ a-x-1 by omega))]
  · rw [abs_of_nonneg (by change (0:ℤ) ≤ x-a; omega)]
    linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℤ) ≤ x-a by omega),
      mul_nonneg hL (mul_nonneg (show (0:ℤ) ≤ x-a by omega) (show (0:ℤ) ≤ x-a-1 by omega))]

theorem total (k d : ℕ) : ∑ i ∈ range (2^k), step k i d = d := by
  induction k generalizing d with
  | zero => simp [step]
  | succ k ih =>
    have pair (m : ℕ) : (∑ i ∈ range (m*2), step (k+1) i d) =
        ∑ i ∈ range m, step k i d := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [Nat.succ_mul, sum_range_succ, sum_range_succ, hm, sum_range_succ]
        simp only [step, show m*2%2 = 0 by omega, show (m*2+1)%2 = 1 by omega,
          show m*2/2 = m by omega, show (m*2+1)/2 = m by omega, add_zero]
        omega
    rw [pow_succ, pair, ih]

theorem granularity (k i d e : ℕ) (h : step k i d = step k i e) :
    e+1 ≤ d+2^k := by
  have he := (bounds k i e).2
  rw [← h] at he
  linarith [(bounds k i d).1]

/-- Two equal step sequences on any interval constrain the slope gap. -/
theorem gap (k s z d e : ℕ) (hz : 0 < z) (hde : d ≤ e)
    (h : ∀ i, s ≤ i → i < s+z → step k i d = step k i e) :
    e*(z+2) ≤ d*(z+2)+4*2^k := by
  induction k generalizing s z d e with
  | zero =>
    have he := h s le_rfl (by omega)
    simp only [step] at he
    rw [he]; omega
  | succ k ih =>
    by_cases hz' : z ≤ 2
    · have hh := granularity _ _ _ _ (h s le_rfl (by omega))
      rcases (show z=1 ∨ z=2 by omega) with rfl|rfl <;> omega
    have aux := ih ((s+1)/2) ((z-1)/2) d e (by omega) hde (by
      intro j hj hk
      have ha := h (2*j) (by omega) (by omega)
      have hb := h (2*j+1) (by omega) (by omega)
      simp only [step,show 2*j/2 = j by omega, show (2*j+1)/2 = j by omega,
        show 2*j%2 = 0 by omega, show (2*j+1)%2 = 1 by omega] at ha hb
      omega)
    rw [pow_succ]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hde
    linarith only [aux, Nat.mul_le_mul_left a (show z+2 ≤ 2*((z-1)/2+2) by omega)]

example : (List.range 8).map (fun i => step 3 i 5) = [0,1,0,1,0,1,1,1] := by decide
end BH
#print axioms BH.slope
#print axioms BH.total
#print axioms BH.gap
