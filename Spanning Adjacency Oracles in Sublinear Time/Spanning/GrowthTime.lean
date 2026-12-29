import Spanning.GrowthFee

namespace Spanning.Stage
open Multi Color Scan Shuffle Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d s δ r : K}

theorem scan_scale (n : ℕ) (dp : 0 ≤ d) (sp : 0 ≤ s) (δp : 0 < δ) (rp : 1 ≤ r) :
    oneLimit n (rounds n) d δ s ≤
      2*n*(min (d/δ) s+r)*(scanFactor (Nat.clog 2 n):K) := by
  let u := min (d/δ) s
  have up : 0 ≤ u := le_min (div_nonneg dp δp.le) sp
  have a : 32*u+4 ≤ (2:K)*(u+r)*20 := by linarith
  have b : 0 ≤ 2*(n:K)*(u+r) := by positivity
  let L := (Nat.clog 2 n:K)
  let j := (rounds n:K)
  change (L+1)*j*n*(32*u+4) ≤ _
  calc
    _ ≤ (L+1)*j*n*(2*(u+r)*20) :=
      mul_le_mul_of_nonneg_left a (by unfold L j; positivity)
    _ = 2*n*(u+r)*((L+1)*(16*j+4*j)) := by ring
    _ ≤ 2*n*(u+r)*((L+1)*(16*j+4*j)+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b
    _ = _ := by unfold L j u rounds scanFactor; push_cast; rfl

theorem time_tradeoff (hn : 2 ≤ n) (dp : 0 ≤ d) (sp : 0 ≤ s) (δp : 0 < δ) (rp : 1 ≤ r) :
    runtime n d δ s (2*r) ≤
      (n*min (d/δ) s+n*r)*(2*multiplier (Nat.clog 2 n):ℕ) := by
  let u := min (d/δ) s
  let p := 2*(n:K)*(u+r)
  have up : 0 ≤ u := le_min (div_nonneg dp δp.le) sp
  have np : (n:K) ≤ p := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (show (1:K) ≤ 2*(u+r) by linarith) |>.trans_eq (by unfold p; ring)
  have pp : 1 ≤ p := (Nat.one_le_cast.mpr (by omega : 1 ≤ n)).trans np
  have kr : n*(2*(2*r)*rounds n) ≤ p*(2*rounds n) := by
    calc
      _ = 2*(n:K)*r*(2*rounds n) := by ring
      _ ≤ _ := by unfold p; gcongr; exact le_add_of_nonneg_left up
  have cost := fee_scale n np pp kr (scan_scale n dp sp δp rp)
  have b := add_le_add cost (le_mul_of_one_le_right (by norm_num : (0:K) ≤ 14) pp)
  apply (add_le_add (setup_scale n np pp)
    (mul_le_mul_of_nonneg_left b (show (0:K) ≤ Nat.clog 2 n+1 by positivity))).trans_eq
  unfold p u multiplier
  push_cast
  ring

end Spanning.Stage
