import OnlineReachabilityPreservers.ElmGeometry

/-! A common lexicographic order in a half-size box excludes alternating sums. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {q m : ℕ} [Fact (Nat.Prime q)]

def layer (q : ℕ) (x : Fin (m*m)) : ZMod q × ZMod q :=
  (x.divNat.val,x.modNat.val)

theorem minor {x y : Fin (m*m)} (lt : x < y) (eq : x.divNat.val = y.divNat.val) :
    x.modNat.val < y.modNat.val := by
  have a := Nat.mod_add_div x.val m
  have b := Nat.mod_add_div y.val m
  change x.val / m = y.val / m at eq
  rw [eq] at a
  change x.val % m < y.val % m
  have h : x.val < y.val := lt
  omega

theorem tight (fit : 2*(m-1) < q) {x y z w : Fin m} (a : x.val ≤ y.val) (b : z.val ≤ w.val)
    (e : (y.val : ZMod q) - x.val + ((w.val : ZMod q) - z.val) = 0) :
    x.val = y.val ∧ z.val = w.val := by
  rw [← Nat.cast_sub a,← Nat.cast_sub b,← Nat.cast_add,CharP.cast_eq_zero_iff (ZMod q) q] at e
  by_contra h
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) e

theorem box (fit : 2*(m-1) < q) {x y z w : Fin (m*m)} (a : x < y) (b : z < w)
    (e : (layer q y).1-(layer q x).1 + ((layer q w).1-(layer q z).1) = 0 ∧
      (layer q y).2-(layer q x).2 + ((layer q w).2-(layer q z).2) = 0) : False := by
  obtain ⟨l,h⟩ := tight (x := x.divNat) (y := y.divNat) (z := z.divNat) (w := w.divNat) fit
    (Nat.div_le_div_right a.le) (Nat.div_le_div_right b.le) e.1
  have xy := minor a l
  have zw := minor b h
  exact xy.ne (tight fit xy.le zw.le e.2).1

theorem ordered (fit : 2*(m-1) < q) {x y : Fin (m*m)} (a : x < y) :
    layer q x ≠ layer q y := by
  intro h
  exact box fit a a (by rw [h];simp)

end OnlineReachabilityPreservers.Elm
