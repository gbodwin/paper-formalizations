import Spanning.RankMeter

namespace Spanning.Random

def capacity (j w d : ℕ) := d*(j*w)

theorem seed_card (j w d : ℕ) :
    Fintype.card (Seed j w d) = 2 ^ capacity j w d := by
  simp only [Seed,Rect,Block,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    capacity,← pow_mul]
  congr 1
  ring

theorem capacity_charge (j w d : ℕ) :
    capacity j w d ≤ d * Shuffle.effort j w := by
  apply Nat.mul_le_mul_left
  unfold Shuffle.effort
  exact (Nat.mul_le_mul_left j (show w ≤ 7*w+11 by omega)).trans (Nat.le_add_left ..)

end Spanning.Random
