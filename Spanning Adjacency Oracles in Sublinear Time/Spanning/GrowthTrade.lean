import Spanning.GrowthSize
import Spanning.GrowthCut

namespace Spanning.Stage
open Multi Color Scan GeneralRead Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {d s b r : K}

def Trade (I : Input n) (hn : 2 ≤ n) (m : Mode) (d s b r edges : K)
    (z : Seeds I m ⌈r⌉₊) :=
  let q := loop I hn m ⌈r⌉₊ z
  (q.steps:K) ≤ (n*min (d/realCut I hn b) s+n*r)*(2*multiplier (Nat.clog 2 n):ℕ) ∧
    ∃ H, Checks m I q.val H ∧ Spanner I.graph H m.stretch ∧ (H.card:K) ≤ edges

theorem trade_three (I : Input n) (hn : 2 ≤ n)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rp : 1 ≤ r) (bp : 1 ≤ b) (be : b^2 = n) :
    let δ := realCut I hn b
    rare (n^92) (Trade I hn .three d s b r (threeFactor n*((n:K)^2/δ+(n:K)^2/r))) := by
  intro δ
  obtain ⟨p,h⟩ := rounded_cut I hn .three bp be
  apply (theorem_4_5 I hn sp root avg rp).weaken
  intro z ok
  obtain ⟨t,H,q,a,c⟩ := ok
  refine ⟨t.trans (actual_time I hn .three (root ▸ sq_nonneg s) sp rp p h),H,q,a,
    c.trans ((bound_three n _ rp).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) p h) le_rfl) (Nat.cast_nonneg _)

theorem trade_five (I : Input n) (hn : 2 ≤ n)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rp : 1 ≤ r) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    rare (n^92) (Trade I hn .five d s b r
      (fiveFactor n*((n:K)^2/δ^2+(n:K)^2/(r*δ)+n))) := by
  intro δ
  obtain ⟨p,h⟩ := rounded_cut I hn .five bp be
  apply (theorem_5_7 I hn sp root avg rp).weaken
  intro z ok
  obtain ⟨t,H,q,a,c⟩ := ok
  refine ⟨t.trans (actual_time I hn .five (root ▸ sq_nonneg s) sp rp p h),H,q,a,
    c.trans ((bound_five n (p.trans_le h) rp).trans ?_)⟩
  have pp : 0 < r := zero_lt_one.trans_le rp
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos p 2) (pow_le_pow_left₀ p.le h 2))
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos pp p)
      (mul_le_mul_of_nonneg_left h pp.le))) le_rfl) (Nat.cast_nonneg _)

end Spanning.Stage
