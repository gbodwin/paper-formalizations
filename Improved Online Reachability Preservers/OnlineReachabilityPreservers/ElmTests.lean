import OnlineReachabilityPreservers.ElmBox

/-! Displacement after interchanging slopes and layers in the quadratic table. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Hazel
variable {q m : ℕ} [Fact (Nat.Prime q)] {r : ZMod q}

theorem tests (ns : ¬ IsSquare r) (fit : 2*(m-1) < q) :
    Cedar.Tests (fun (i : ZMod q) (x : Fin (m*m)) => point r (layer q x) i) := by
  constructor
  · intro a d x w xw ad e
    apply ordered fit xw
    apply separate (r := r) (sub_ne_zero.mpr ad)
    unfold shift
    unfold Cedar.step at e
    linear_combination (norm := abel) -e
  · intro a b d x y w xy yw ab bd ad e
    apply two (x := layer q x) (y := layer q y) (z := layer q y) (w := layer q w)
      ns _ (sub_ne_zero.mpr ad) (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr bd)
      (ordered fit (xy.trans yw))
    unfold Match shift
    unfold Cedar.step at e
    linear_combination (norm := abel) -e
  intro a b c d x y z w xy yz zw ab bc cd ad e
  apply box fit xy zw
  apply alternating ns _ (sub_ne_zero.mpr ad) (sub_ne_zero.mpr ab.symm)
    (sub_ne_zero.mpr bc.symm) (sub_ne_zero.mpr cd)
    (ordered fit ((xy.trans yz).trans zw)) (ordered fit zw)
  unfold Match shift
  unfold Cedar.step at e
  linear_combination (norm := abel) -e

end OnlineReachabilityPreservers.Elm
