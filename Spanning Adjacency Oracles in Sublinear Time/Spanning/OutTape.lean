import Spanning.OutComplete
import Spanning.FairCapacity

namespace Spanning.Out
open Finset Shuffle Random Adjacency
variable {n c C : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

theorem coin_count (I : Input n) (d : ℕ) :
    ∃ b ≤ allowance n d, Fintype.card (SeedFor I d) = 2^b := by
  refine ⟨_,?_,seed_card ..⟩
  have a : depth I d (extra n) ≤ (extra n+1)*(n*d) :=
    (depth_cap ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)))
  have h := Nat.mul_le_mul_right (effort (trials n) (Nat.clog 2 n)) a
  refine (capacity_charge ..).trans (h.trans ?_)
  unfold allowance
  dsimp only
  rw [Nat.mul_add]
  omega

open Classical in
theorem alternate_finite (source : Holm c C) (cp : 0 < C)
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n c C ε
    Polylog readSSS (fun _ a => RAM.Readable a) ∧
    ∃ b : ℕ, (b:K) ≤ (n:K)*rate n c C/ε ∧ Fintype.card (SeedFor I d) = 2^b ∧
      n^93*(univ.filter fun x : SeedFor I d =>
        ¬Good I ε c C (obtainOracle I d x)).card ≤ 2^b := by
  intro d
  obtain ⟨a,u⟩ := alternative source cp I hn ep es
  obtain ⟨b,f,g⟩ := coin_count I d
  exact ⟨a,b,(Nat.cast_le.mpr f).trans (rate_ok hn ep es c C),g,u.trans_eq g⟩

end Spanning.Out
