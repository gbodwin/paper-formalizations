import Spanning.StageMain
import Spanning.FairScales

namespace Spanning.Stage
open Multi Scan Finset Random
variable {n : ℕ}

theorem prefix_timely (I : Input n) (l j : ℕ) :
    timely I.graph l j (n*prefixCount I l) := by
  unfold timely prefixCount
  split <;> simp

theorem bit_scale (I : Input n) (r l : ℕ) :
    scaleBits I r l ≤ fee n (rounds n) (2*r*rounds n) (n*prefixCount I l) := by
  refine (capacity_charge ..).trans ?_
  have h : depth I l (2*r*rounds n) ≤ n*(2*r*rounds n)+n+n*prefixCount I l :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left n (min_le_left ..)) _)
      (Nat.mul_le_mul_left n (min_le_left ..))
  have a := Nat.mul_le_mul_right (Shuffle.effort (rounds n) (Nat.clog 2 n)) h
  unfold fee
  rw [Nat.mul_add]
  omega

theorem full_bits (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    ∃ b ≤ n*base .three n*multiplier (Nat.clog 2 n),
      Fintype.card (Seeds I m (base m n)) = 2^b := by
  refine ⟨∑ i : Indices I m, scaleBits I (base m n) (levelAt I m i),?_,?_⟩
  · let j := rounds n
    let cap := fee n j (2*base .three n*j) (worstScan n j)+14
    refine le_trans ?_ (worst_factor hn)
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.mul_le_mul_right cap (axis_count I.graph (base m n)))
    refine le_trans (sum_le_sum (g := fun _ => cap) ?_) (by simp [Indices])
    intro i _
    exact (bit_scale ..).trans ((fee_mono _ _
      (Nat.mul_le_mul_right j (Nat.mul_le_mul_left _ (base_le_square hn m)))
      (worst_scan hn (scale_pos hn i) (prefix_timely I _ _))).trans (Nat.le_add_right ..))
  · unfold Seeds
    rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun _ _ => seed_card ..

end Spanning.Stage
