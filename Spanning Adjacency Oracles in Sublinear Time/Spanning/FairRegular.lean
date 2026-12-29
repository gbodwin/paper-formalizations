import Spanning.FairCapacity
import Spanning.Priced

namespace Spanning.Price
open Shuffle Random

theorem regular_tape (n C r : ℕ) :
    ∃ b ≤ total n C r, Fintype.card (Coins n C r) = 2 ^ b := by
  refine ⟨_,?_,seed_card ..⟩
  refine (capacity_charge ..).trans ?_
  unfold total coinPrice
  rw [Nat.mul_add]
  omega

end Spanning.Price
