import TrialCosts2
namespace GraphRegularity.Gate.Trial.Growth
open Unary
def Good (x : Plan) := Poly x.value ∧ Poly x.ticks
theorem goodDim : Good dim := ⟨first,g_Addr_addCost first⟩
theorem goodBound : Good Unary.bound := ⟨second,g_Addr_addCost second⟩
theorem goodFactor : Good Unary.factor := ⟨third,g_Addr_addCost third⟩
theorem goodSmall (b : Bool) : Good (Unary.small b) :=
  ⟨constant (if b then 1 else 0),constant 0⟩
variable {x y : Plan}
theorem plus (h : Good x) (g : Good y) : Good (x+y) :=
  ⟨add h.1 g.1,g_Trial_Box_join h.2 (g_Trial_Box_join g.2 (g_Trial_Unary_opCost false h.1 g.1))⟩
theorem times (h : Good x) (g : Good y) : Good (x*y) :=
  ⟨mul h.1 g.1,g_Trial_Box_join h.2 (g_Trial_Box_join g.2 (g_Trial_Unary_opCost true h.1 g.1))⟩
theorem num (c : ℕ) : Good (literal c) := by
  induction c with
  | zero => exact goodSmall false
  | succ c ih => exact plus ih (goodSmall true)
theorem sizeG (a : Good x) (b : Good y) : Good (Unary.size x y) :=
  plus (times a (plus b (num 1))) b
theorem minorG (a : Good x) (b : Good y) : Good (minor x y) :=
  times a (plus a (times (plus (times a a) (num 1)) b))
theorem detG (a : Good x) (b : Good y) : Good (det x y) :=
  plus (minorG a b) (minorG a b)
variable {z t : Plan}
theorem formG (a : Good x) (b : Good y) (c : Good z) (d : Good t) : Good (form x y z t) :=
  plus (plus (times a (plus (plus c (plus (plus (plus d d) (plus d d)) (num 1))) (num 1)))
    (times (times a a) (plus (plus (plus b d) d) (num 1)))) (num 1)
theorem twiceG (a : Good x) (b : Good y) (c : Good z) (d : Good t) : Good (twice x y z t) :=
  plus (plus (formG a b c d) (formG a b c d)) (num 1)
theorem keepG (a : Good x) (b : Good y) : Good (Unary.keep x y) :=
  detG (times (num 2) a) (twiceG a b b (num 0))
theorem outputG (a : Good x) (b : Good y) (d : Good t) : Good (Unary.output x y t) :=
  plus (plus d (plus (plus (plus (plus (formG a b b d) (num 0)) (num 1))
    (twiceG a b b d)) d)) (num 1)
theorem testG (a : Good x) (b : Good y) : Good (Unary.test x y) :=
  outputG a (sizeG (num 4) b) (keepG a (sizeG (num 4) b))
theorem stageG (a : Good x) (b : Good y) : Good (Unary.stage x y) :=
  plus (sizeG (num 4) b) (testG a b)
theorem capacityG (a : Good x) (b : Good y) : Good (Unary.capacity x y) :=
  plus (stageG a b) (keepG a (stageG a b))
theorem precG (a : Good x) (b : Good y) : Good (Unary.prec x y) :=
  plus (sizeG (plus (times (num 4) (plus (plus (times a (num 5))
    (times a (plus (times a (num 3)) (num 1)))) (num 1))) (num 6)) b) (num 1)
end GraphRegularity.Gate.Trial.Growth
