import Spanning.FairCapacity
import Spanning.StageAxis

namespace Spanning.Stage
open Random Finset Multi
variable {n : ℕ} (I : Input n) (m : Mode) (r : ℕ)

def scaleBits (l : ℕ) :=
  capacity (rounds n) (Nat.clog 2 n) (depth I l (2*r*rounds n))

theorem scale_charge (l : ℕ) (w : Vertex n → ℕ) :
    scaleBits I r l ≤ fee n (rounds n) (2*r*rounds n) (cost I l (rounds n) w) := by
  refine (capacity_charge ..).trans ?_
  have h := Nat.mul_le_mul_right (Shuffle.effort (rounds n) (Nat.clog 2 n))
    (depth_cost I l (2*r*rounds n) (rounds n) w)
  unfold fee
  rw [Nat.mul_add]
  omega

theorem layers_tape (w : Indices I m → Vertex n → ℕ) :
    ∃ b ≤ ∑ i : Indices I m, fee n (rounds n) (2*r*rounds n)
      (cost I (levelAt I m i) (rounds n) (w i)),
      Fintype.card (Seeds I m r) = 2 ^ b := by
  refine ⟨∑ i : Indices I m, scaleBits I r (levelAt I m i),
    sum_le_sum (fun i _ => scale_charge I r _ (w i)),?_⟩
  unfold Seeds
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun _ _ => seed_card ..

end Spanning.Stage
