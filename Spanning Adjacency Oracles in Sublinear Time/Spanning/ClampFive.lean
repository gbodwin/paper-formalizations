import Spanning.RegularTrade

namespace Spanning.Price
open Regular Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {D C r : K} {I : Input n}

omit [FloorSemiring K] in
theorem clamp_band (hn : 1 < n) (p : Band I.graph D C) (rp : 0 < r) (capr : r ≤ C*D) :
    Parameters I.graph D C (max 1 r) := by
  have dp : 0 < D := by
    by_contra! h
    have e := le_antisymm h p.dp
    rw [e,mul_zero] at capr
    exact rp.not_ge capr
  let v : Vertex n := ⟨0,by omega⟩
  have pos : 0 < deg I.graph v := by
    by_contra! h
    have a := p.lower v
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at a
    exact dp.not_ge a
  have lo : (1:K) ≤ deg I.graph v := by exact_mod_cast (show 1 ≤ deg I.graph v from pos)
  exact ⟨p.cp,dp,le_max_left ..,max_le (lo.trans (p.upper v)) capr,p.lower,p.upper⟩

/- The corrected 5.3 for every positive r up to CD. The time parameter
is max(1,r), while the edge estimate retains the requested r. -/
open Classical in
theorem positive_regular_five (hn : 1 < n) (p : Band I.graph D C) (rp : 0 < r)
    (capr : r ≤ C*D) :
    let y := max 1 r
    let c := ⌈C⌉₊
    (∃ b : ℕ, Fintype.card (Seed n C y) = 2^b ∧
      (b:K) ≤ (workFactor c n:K)*(n*y)) ∧
    n^21*(univ.filter fun x : Seed n C y =>
      ¬Limits .five I y ((edgeFactor .five c n:K)*(n+(n:K)^2/(D*r)))
        (workFactor c n) (runReal .five (clamp_band hn p rp capr) x)).card ≤
      Fintype.card (Seed n C y) := by
  intro y c
  have u := clamp_band hn p rp capr
  refine ⟨seed_limit hn C u.rp,le_trans ?_ (trade_regular .five hn u)⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨t,H,e,a,b⟩
  refine bad ⟨t,H,e,a,b.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left
    (sq_nonneg _) (mul_pos u.dp rp) (mul_le_mul_of_nonneg_left (le_max_right ..)
    u.dp.le))) (Nat.cast_nonneg _)

end Spanning.Price
