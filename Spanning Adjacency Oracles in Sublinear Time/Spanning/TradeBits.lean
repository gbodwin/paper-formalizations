import Spanning.ScaleFullBits
import Spanning.GrowthTrade

namespace Spanning.Stage
open Multi Scan Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {d s b r : K}

theorem bits_trade (I : Input n) (hn : 2 ≤ n) (m : Mode)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rp : 1 ≤ r) (bp : 1 ≤ b) (be : b^degreePower m = n) :
    ∃ z : ℕ, Fintype.card (Seeds I m ⌈r⌉₊) = 2^z ∧
      (z:K) ≤ (n*min (d/realCut I hn b) s+n*r)*(2*multiplier (Nat.clog 2 n):ℕ) := by
  refine ⟨∑ i : Indices I m, scaleBits I ⌈r⌉₊ (levelAt I m i),?_,?_⟩
  · unfold Seeds
    rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun _ _ => Random.seed_card ..
  obtain ⟨p,h⟩ := rounded_cut I hn m bp be
  have dp : (0:K) < cutoff I hn m := p.trans_le h
  have dn : 0 ≤ d := root ▸ sq_nonneg s
  have tp : 0 ≤ 2*r := by positivity
  let c := charge n (rounds n) (2*r) (oneLimit n (rounds n) d (cutoff I hn m) s)
  have cp : 0 ≤ c := charge_nonnegative _ _ dn sp dp tp
  have sz : (Fintype.card (Indices I m):K) ≤ (Nat.clog 2 n:K)+1 := by
    exact_mod_cast axis_count I.graph (base m n)
  refine le_trans ?_ (actual_time I hn m dn sp rp p h)
  rw [runtime,Nat.cast_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (show (0:K) ≤ setupFee n+9 by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right sz (show 0 ≤ c+14 by positivity))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have scale : (cutoff I hn m:K) ≤ 2*(levelAt I m i:K) := by
    exact_mod_cast lower (cutoff_threshold I.graph hn (base m n)) i
  exact (Nat.cast_le.mpr (bit_scale ..)).trans ((charged_scale hn (scale_pos hn i)
    (rounds_pos hn) dp scale sp root avg (prefix_timely I _ _) (round_cost rp)).trans
      (le_add_of_nonneg_right (by norm_num)))

end Spanning.Stage
