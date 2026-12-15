import OnlineReachabilityPreservers.FacetsIndex

/-! Combine endpoint estimates and cancel both budgets before taking a power root. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {X Y r s U V W Z : ℕ}

theorem Bound.combine {i j m e A : ℕ}
    (h : Bound X Y r U V) (k : Bound X Y s W Z) (v : 0 < V) (z : 0 < Z)
    (eq : U^i*W^j = V^i*Z^j*A^e)
    (deg : r*i+s*j = m*e) (pos : 0 < e) : X^m ≤ A*Y^m := by
  apply (Nat.pow_le_pow_iff_left pos.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < V^i*Z^j)
  calc
    _ = (V*X^r)^i*(Z*X^s)^j := by
      rw [← pow_mul,← deg,pow_add,pow_mul,pow_mul,mul_pow,mul_pow]
      ring
    _ ≤ (U*Y^r)^i*(W*Y^s)^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left k _)
    _ = U^i*W^j*Y^(r*i+s*j) := by
      rw [pow_add,pow_mul,pow_mul,mul_pow,mul_pow]
      ring
    _ = _ := by rw [eq,deg,pow_mul,mul_pow]; ring

variable {a b : ℕ}

theorem Bands.middle (h : Bands a b X Y) (ha : 0 < a) (hb : 0 < b)
    (l : a^4 ≤ b^5) (u : b^8 ≤ a^7) :
    X^72 ≤ a*Y^72 ∧ X^60 ≤ b*Y^60 :=
  ⟨(h.quad l).combine (h.left u) (i := 8) (j := 5) (e := 3)
    (by positivity) (by positivity) (by ring) rfl (by decide),
   (h.quad l).combine (h.left u) (i := 7) (j := 4) (e := 3)
    (by positivity) (by positivity) (by ring) rfl (by decide)⟩

theorem Bands.upper (h : Bands a b X Y) (ha : 0 < a) (hb : 0 < b)
    (l : a^7 ≤ b^8) : X^45 ≤ a*Y^45 ∧ X^42 ≤ b*Y^42 :=
  ⟨(h.right l).combine h.cube (i := 1) (j := 8) (e := 1)
    (by positivity) hb (by ring) rfl (by decide),
   (h.right l).combine h.cube (i := 1) (j := 7) (e := 1)
    (by positivity) hb (by ring) rfl (by decide)⟩

end OnlineReachabilityPreservers.Facets
