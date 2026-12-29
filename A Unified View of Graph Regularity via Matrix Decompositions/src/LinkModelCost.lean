import LinkModel
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

namespace Estimate
open Price
variable {ι : Type} {z W D N R : ι → ℕ}
theorem tickG (w : Poly z W) : Poly z (fun i => ticks (W i)) := by
  have x := g_Addr_binTime (g_Addr_binTime (g_Orbit_cost w (constant 2)) (g_Orbit_cost w (constant 3)))
    (g_Orbit_cost w (constant 6))
  have y := g_Addr_binTime (g_Orbit_cost w (constant 4)) (g_Orbit_cost w (constant 5))
  exact add (add (g_Addr_binTime (g_Addr_binTime (g_Addr_binTime x y) (g_Orbit_cost w (constant 1))) y)
    (g_Addr_saveTime w (g_Key_K (constant 4)))) (constant 1)
theorem readG (w : Poly z W) (d : Poly z D) : Poly z (fun i => readCost (W i) (D i)) :=
  add (tickG w) (add (add (add (g_Key_per w) (constant 1))
    (add (add (add (mul w (add d (constant 1))) (constant 1)) (constant 1)) (constant 1))) (constant 1))
theorem calcG (w : Poly z W) (t : Poly z R) (d : Poly z D) : Poly z (fun i => calcCost (W i) (R i) (D i)) := by
  have a := g_Trial_Handoff_target (constant 4) w t
  exact g_Trial_Box_join (g_Trial_Handoff_widenCost (constant 4) w t)
    (g_Trial_Box_join a (g_Trial_Box_join (readG a d) (mul (constant 7) (add a (constant 1)))))
theorem multiG : Growth.Good multiple :=
  Growth.times (Growth.times (Growth.num 4) Growth.goodDim) Growth.goodBound
theorem computationG (n : Poly z N) (r : Poly z R) : Poly z (fun i => computation (N i) (R i)) :=
  g_Trial_Box_join (g_Addr_addCost n) (g_Trial_Box_join (g_Trial_Handoff_depthCost n)
    (g_Trial_Box_join (plug multiG.2 r (clog n) (constant 0)) (clog n)))
theorem runtimeG (n : Poly z N) (r : Poly z R) (w : Poly z W) (d : Poly z D)
    (cap : Poly z (fun i => Join.cap (N i) (D i) (R i))) :
    Poly z (fun i => time (N i) (R i) (W i) (D i)) := by
  have b := g_Trial_Handoff_room w d
  have t := mul (mul (constant 4) r) (clog n)
  have v := g_Trial_Box_join (computationG n r) (g_Trial_Box_join (g_Addr_addCost w) (calcG w t d))
  exact g_Trial_Box_join (g_Trial_Box_join v (g_Trial_Box_join
    (g_Trial_Handoff_widenCost n w d) (g_Trial_Handoff_orderCost n r))) (g_Trial_Box_join
      (g_Trial_Handoff_routeCost n r b d cap) (g_Trial_Handoff_cleanCost n r b))
end Estimate
end Model
end GraphRegularity.Gate.Trial.Handoff
