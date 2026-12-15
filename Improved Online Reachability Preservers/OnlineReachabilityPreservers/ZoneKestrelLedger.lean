import OnlineReachabilityPreservers.SharedBinsCleaning
import OnlineReachabilityPreservers.ZoneJuniperRectangle

/-! If all four rectangles fail, the cost for the long paths and high-degree vertices
is both too large and too small. All quantities below are scaled by np. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel

/-- M is the reference mass, m the mass after trimming, H the sum of
incidences at the two heavy sets (counting their intersection D twice).
U is the sum of one cap per heavy label. Z is the budget fraction used by
the heavy labels, weighted by M. -/
theorem impossible {M m H D U Z : ℕ}
    (pos : 0 < M) (tail : 31*M ≤ 32*m)
    (cover : H ≤ 3*U) (floor : 31*Z ≤ 8*U)
    (plain : 2*(m+U) ≤ M + 2*H)
    (cross : 9*H ≤ 5*M + 5*Z + 18*D)
    (core : 16*D ≤ 15*Z) : False := by
  omega

end OnlineReachabilityPreservers.Kestrel
