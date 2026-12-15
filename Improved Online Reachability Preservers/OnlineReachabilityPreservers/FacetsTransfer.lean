import OnlineReachabilityPreservers.FacetsWide

/-! Truncation and distinct cleaning preserve the whole family of power bounds at once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {a b H M T U V r : ℕ}

theorem Bound.clean (h : Bound H (5632*M) r U V) (le : V ≤ U)
    (keep : min H M ≤ 18*392*T) : Bound H (39739392*T) r U V := by
  unfold Bound at *
  rcases le_total H M with e|e
  · rw [min_eq_left e] at keep
    exact Nat.mul_le_mul le (Nat.pow_le_pow_left (keep.trans (Nat.mul_le_mul_right T (by decide))) _)
  rw [min_eq_right e] at keep
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  exact (Nat.mul_le_mul_left 5632 keep).trans_eq (by ring)

theorem Bands.clean (h : Bands a b H (5632*M)) (le : b ≤ a)
    (keep : min H M ≤ 18*392*T) : Bands a b H (39739392*T) :=
  ⟨fun e => (h.thin e).clean e keep,fun e => (h.quad e).clean e keep,
   fun e => (h.left e).clean e keep,fun e => (h.right e).clean e keep,h.cube.clean le keep⟩

structure Profile (a b H T : ℕ) : Prop extends Bands a b H (39739392*T) where
  wide : a^11 ≤ b^15 → H^45 ≤ a*(39739392*T)^45
  small : a^56 ≤ b^75 → H^42 ≤ b*(39739392*T)^42
  middle : a^4 ≤ b^5 → b^8 ≤ a^7 →
    H^72 ≤ a*(39739392*T)^72 ∧ H^60 ≤ b*(39739392*T)^60

theorem profile (ha : 0 < a) (hb : 0 < b) (pt : 0 < T)
    (h : Bands a b H (39739392*T)) : Profile a b H T :=
  ⟨h,h.wide ha hb (by positivity),h.wide_small ha hb (by positivity),h.middle ha hb⟩

end OnlineReachabilityPreservers.Facets
