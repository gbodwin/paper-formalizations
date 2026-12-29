import TorusScale

namespace ReachabilityPreservers.Torus
section
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n s p h w r : K}
variable (hn : 0 < n) (hs : 0 < s) (hp : 0 < p)
    (hh : 0 < h) (hw : 0 < w) (hr : 0 < r)
    (H : h^2*p = n*s) (W : w^10*n^3*s^7 = p^13) (R : r^10*n^3 = (p*s)^3)

include hn hs hp hr R in
theorem radius_iff : 1 ≤ r ↔ n ≤ p*s := by
  rw [← pow_le_pow_iff_left₀ zero_le_one hr.le (by decide : 10 ≠ 0),
    ← mul_le_mul_iff_left₀ (show 0 < n^3 by positivity),one_pow,one_mul,R,
    pow_le_pow_iff_left₀ hn.le (by positivity) (by decide : 3 ≠ 0)]

include hn hs hp hh hr H R in
theorem height_iff : 4*r ≤ h ↔ 4^5*p^4 ≤ n^4*s := by
  rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4*r) hh.le (by decide : 10 ≠ 0),
    ← mul_le_mul_iff_left₀ (show 0 < p^5*n^3 by positivity)]
  have x : (4*r)^10*(p^5*n^3) = (4^5*p^4)^2*s^3 := by
    rw [show (4*r)^10*(p^5*n^3) = 4^10*p^5*(r^10*n^3) by ring,R]
    ring
  have y : h^10*(p^5*n^3) = (n^4*s)^2*s^3 := by
    rw [show h^10*(p^5*n^3) = (h^2*p)^5*n^3 by ring,H]
    ring
  rw [x,y,mul_le_mul_iff_left₀ (by positivity),
    pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)]

include hn hs hp hh hw H W in
theorem width_iff : h ≤ w ↔ n^4*s^6 ≤ p^9 := by
  rw [← pow_le_pow_iff_left₀ hh.le hw.le (by decide : 10 ≠ 0),
    ← mul_le_mul_iff_left₀ (show 0 < p^5*n^3*s^7 by positivity)]
  have x : h^10*(p^5*n^3*s^7) = (n^4*s^6)^2 := by
    rw [show h^10*(p^5*n^3*s^7) = (h^2*p)^5*n^3*s^7 by ring,H]
    ring
  have y : w^10*(p^5*n^3*s^7) = (p^9)^2 := by
    rw [show w^10*(p^5*n^3*s^7) = p^5*(w^10*n^3*s^7) by ring,W]
    ring
  rw [x,y,pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)]

include hn hs hp hh hw hr H W R in
theorem identities : h^3*r^5 = s^3 ∧ h^2*w = n*r ∧
    (h*w)^3*r^2 = p^3 ∧ (h^2*w)^15 = (n^4*p*s)^3*r^5 := by
  have src : h^3*r^5 = s^3 := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    apply mul_right_cancel₀ (show p^3*n^3 ≠ 0 by positivity)
    rw [show (h^3*r^5)^2*(p^3*n^3) = (h^2*p)^3*(r^10*n^3) by ring,H,R]
    ring
  have grid : h^2*w = n*r := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
    apply mul_right_cancel₀ (show p^10*n^3*s^7 ≠ 0 by positivity)
    rw [show (h^2*w)^10*(p^10*n^3*s^7) = (h^2*p)^10*(w^10*n^3*s^7) by ring,H,W,
      show (n*r)^10*(p^10*n^3*s^7) = n^10*p^10*s^7*(r^10*n^3) by ring,R]
    ring
  refine ⟨src,grid,?_,?_⟩
  · apply mul_right_cancel₀ (show h^3*r^5 ≠ 0 by positivity)
    rw [show (h*w)^3*r^2*(h^3*r^5) = (h^2*w)^3*r^7 by ring,grid,src,
      show (n*r)^3*r^7 = r^10*n^3 by ring,R]
    ring
  · rw [grid,show (n*r)^15 = n^12*(r^10*n^3)*r^5 by ring,R]
    ring

end
end ReachabilityPreservers.Torus
