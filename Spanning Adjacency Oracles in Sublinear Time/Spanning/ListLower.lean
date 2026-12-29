import Spanning.ListCut

namespace Spanning.Explicit
open Finset
variable {r p : ℕ} {X : Type}

/- Explicit-output obstruction, PDF p. 3. A seed fixes the entire
adaptive algorithm and its complete returned edge set. Even if printing
costs nothing, an r-regular input on 4r vertices needs quadratic probes. -/
open Classical in
theorem list_lower (coins : Finset X) (live : coins.Nonempty) (T : X → Printer r p)
    (C : ℕ) (good : ∀ I : Input (4*r), (∀ v, I.degree v = r) →
      coins.card ≤ C*(coins.filter fun w => succeeds (T w) I).card) :
    (4*r)^2 ≤ 16*C*(p+1) := by
  let A (t : Tile r) (w : X) := if succeeds (T w) (board (some t)) then 1 else (0:ℕ)
  have row (t : Tile r) : coins.card ≤ C*∑ w ∈ coins, A t w := by
    have h := good (board (some t)) (degree _)
    rw [Lower.filter_sum] at h
    exact h
  have col (w : X) : ∑ t, A t w ≤ p+1 := by
    have h := per_seed (T w)
    rw [Lower.filter_sum] at h
    exact h
  have bound : r*r ≤ C*(p+1) := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr live)
    calc
      _ = ∑ _ : Tile r, coins.card := by simp [Tile]
      _ ≤ ∑ t : Tile r, C*∑ w ∈ coins, A t w := sum_le_sum fun t _ => row t
      _ = C*∑ w ∈ coins, ∑ t : Tile r, A t w := by rw [← mul_sum,sum_comm]
      _ ≤ C*∑ _ ∈ coins, (p+1) := Nat.mul_le_mul_left _ (sum_le_sum fun w _ => col w)
      _ = _ := by simp [mul_comm,mul_left_comm]
  linarith

end Spanning.Explicit
