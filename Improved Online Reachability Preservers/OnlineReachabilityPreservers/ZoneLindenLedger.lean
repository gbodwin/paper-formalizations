import OnlineReachabilityPreservers.ZoneKestrelTwelve
import OnlineReachabilityPreservers.SluiceRows

/-! Arbitrary support sizes and two independent scales. The cost of
a support is the sum of its two normalized sizes after scaling. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden

/-- R is the scaled support cost times M and Z the part on heavy labels.
The variables m, U, H and D are as in Kestrel.impossible, using the two
scaled caps and measuring all masses in units of 1/(np). -/
def Small (t m R : ℕ) : Prop :=
  (t = 2 ∧ 25*R ≤ 49*m) ∨ (t = 3 ∧ 10*R ≤ 17*m) ∨ (t = 4 ∧ 8*R ≤ 13*m)

theorem impossible {t m R Z U H D : ℕ}
    (pos : 0 < m) (cost : Small t m R)
    (ceiling : H ≤ t*U) (floor : 31*Z ≤ 8*U)
    (plain : 16*(m+U) ≤ 5*R + 16*H)
    (cross : 16*H + 5*Z ≤ 5*R + 5*t*Z + 32*D)
    (core : 16*D ≤ 5*t*Z) : False := by
  rcases cost with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

end OnlineReachabilityPreservers.Linden
