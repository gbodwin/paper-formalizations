import Spanning.FairCapacity
import Spanning.LevelMachine

namespace Spanning.Levels
open Random

theorem higher_tape {n : ℕ} (I : Input n) (k j : ℕ) (m : Vertex n → ℕ) :
    ∃ b ≤ workUnits I k m * priceFactor n j, Fintype.card (Toss I k j m) = 2 ^ b := by
  refine ⟨_,?_,seed_card ..⟩
  refine (capacity_charge ..).trans (Nat.mul_le_mul ?_ ?_)
  · unfold allocated workUnits
    rw [add_comm _ (k*n)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ k)) _
  · unfold priceFactor
    omega

end Spanning.Levels
