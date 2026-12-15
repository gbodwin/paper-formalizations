import OnlineReachabilityPreservers.ElmBound
import OnlineReachabilityPreservers.DimensionOutput
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility

/-! Logarithmic lower estimates for the indexed full maximum at cutoff four. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
/-- A common upper bound on the known lower estimates, including every positive
box dimension. This predicate does not itself assert that a maximum exists. -/
def Above (x y z : ℝ) : Prop :=
  Cedar.lower (max x y) (min x y) ≤ z ∧ Elm.floorLog x y ≤ z ∧ Hazel.floorLog x y ≤ z ∧
    ∀ h : ℕ, 0 < h → y + Box.gain x y h ≤ z

theorem above (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    Above (log n) (log p) (log (7077888*(B:ℝ))) := by
  refine ⟨Cedar.estimate hn hp full, Elm.floor_bound hn hp full,
    Hazel.floor_bound hn hp full, fun h pos => (Box.log_bound hn hp full pos).trans ?_⟩
  have b0 : 0 < B := hn.trans_le ((le_max_left ..).trans (full.dense hn hp))
  exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The two inequalities from the vertex-heavy and path-heavy extreme rays. -/
def Region (a b : ℝ) : Prop :=
  1/4 ≤ 3*a+2*b ∧ 3983/10000 ≤ 3*a+4*b

def bill (x y : ℝ) : ℝ :=
  min (y/8) (min (339/10000*x+1483/20000*y) (3983/30000*x))

theorem pay (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r : Region a b) : bill x y ≤ a*x+b*y := by
  unfold bill
  rcases le_total (3*y) (2*x) with u|u
  · apply min_le_of_left_le
    linarith only [mul_le_mul_of_nonneg_right r.1 hy, mul_le_mul_of_nonneg_left u ha]
  apply min_le_of_right_le
  rcases le_total (3*y) (4*x) with v|v
  · apply min_le_of_left_le
    linarith only [mul_le_mul_of_nonneg_right r.1 (sub_nonneg.mpr v),
      mul_le_mul_of_nonneg_right r.2 (sub_nonneg.mpr u)]
  apply min_le_of_right_le
  linarith only [mul_le_mul_of_nonneg_right r.2 hx, mul_le_mul_of_nonneg_left v hb]

end
end OnlineReachabilityPreservers.FourFrontier
