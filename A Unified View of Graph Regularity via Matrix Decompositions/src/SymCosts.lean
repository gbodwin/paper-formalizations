import SymEmit
import SymTest
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
open Growth
variable {x y : Unary.Params → ℕ}
local notation "J" => g_Trial_Box_join
local notation "B" => g_Addr_binTime
theorem peelG (h : Poly x) : Poly (fun p => peelCost (x p)) :=
  add (add h (constant 1)) (add h (constant 1))
theorem bothG (h : Poly x) : Poly (fun p => bothCost (x p)) := by
  have m := g_Copy_time (add h (constant 1))
  exact J (peelG h) (J (peelG h) (J m (J m (J m m))))
theorem halfG (h : Poly x) (l : Poly y) : Poly (fun p => halveCost (x p) (y p)) := by
  have m := add l (constant 1)
  have f := mul (constant 5) m
  have u := g_Orbit_cost l (constant 1)
  have t := add (add (B (g_Orbit_cost l (constant 5)) (B u u))
    (g_Addr_saveTime l (g_Machine_adjOps h))) (constant 1)
  exact J (peelG l) (J (g_Copy_time f) (J t (J (add f m) (g_Copy_time m))))
theorem turnG (h : Poly x) (l : Poly y) : Poly (fun p => turnCost (x p) (y p)) :=
  J (bothG h) (J (halfG h l) (J (g_Trial_installCost h l) (g_Trial_installCost h l)))
theorem renderG (h : Poly x) (l : Poly y) : Poly (fun p => renderCost (x p) (y p)) := by
  have t := add l (constant 1)
  have f := mul (mul h h) t
  have z := mul h t
  have d := mul (constant 5) t
  have m := g_Trial_timeM h l (constant 5) (constant 1)
  have v := g_Trial_timeV h l (constant 5) (constant 0)
  have r := g_Trial_tileCost h l (B m (B (B v v) m))
  exact J (g_Copy_time f) (J (g_Copy_time f) (J (g_Copy_time z) (J (g_Copy_time d)
    (J r (add d (add z (add f f)))))))
theorem emitG (h : Poly x) (l : Poly y) : Poly (fun p => emitCost (x p) (y p)) :=
  J (g_Trial_blankCost h l) (J (g_Trial_Box_repeatTime (square h) (turnG h l)) (renderG h l))
theorem elapsedG (h : Poly x) (i j : ℕ) : Poly (fun p => elapsed (x p) i j) :=
  add (add (add (mul (constant (2*(i+j+2))) (add h (constant 1)))
    (mul (constant 8) (square h))) (mul (constant 19) h)) (constant 13)
theorem costG (h : Poly x) (l : Poly y) : Poly (fun p => cost (x p) (y p)) := by
  have d := g_Addr_sumTime h (g_Orbit_cost l (constant 0)) (g_Trial_timeM h l (constant 8) (constant 0))
  have f := g_Addr_sumTime h (g_Orbit_cost l (constant 0)) d
  exact add (add (B (B (B (g_Orbit_cost l (constant 7)) (g_Orbit_cost l (constant 5)))
    (g_Orbit_cost l (constant 4))) (B (g_Orbit_cost l (constant 6)) (B f d)))
    (g_Addr_saveTime l (g_Machine_adjOps h))) (constant 1)
theorem testG (h : Poly x) (l : Poly y) : Poly (fun p => testCost (x p) (y p)) := by
  have t := add l (constant 1)
  have d := mul (constant 8) t
  have f := mul (mul h h) t
  exact J (elapsedG l 4 1) (J (g_Copy_time f) (J (g_Copy_time d) (J (costG h l)
    (J (add d f) (J (g_Trial_rebuildTime h l) (J d (elapsedG l 4 0)))))))
theorem planG : Good plan := by
  have h := goodDim
  exact Growth.planG h (sizeG (plus (times (num 4) (plus (plus (times h (num 5))
    (times h (plus (times h (num 3)) (num 1)))) (num 1))) (num 6)) (plus goodBound (num 4))) goodFactor
theorem wideG : Poly (fun p => wide p.1 p.2.1) :=
  g_Machine_Expr_width (g_Machine_adjOps first) (add second (constant 4))
end GraphRegularity.Gate.Trial.Symmetric
