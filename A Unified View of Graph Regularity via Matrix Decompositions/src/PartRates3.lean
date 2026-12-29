import PartRates2
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Launch_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Launch.budget (x0 p) (x1 p) (x2 p)) :=
  (add (g_Launch_cost h0 h1) (g_GraphOut_budget h0 h1 h2))
theorem g_Compact_Graph_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Compact.Graph.cost (x0 p) (x1 p) (x2 p)) :=
  (add (g_Compact_time (constant 2) (g_Depth_width h1)) (add (add (add (g_Depth_width h1) (constant 1)) (add
    (g_Compact_charge h0 (constant 7) (g_Calib_width h0 h1)) (g_Launch_budget h0 h1 h2))) (constant 1)))
end GraphRegularity.Gate.Trial.Growth
