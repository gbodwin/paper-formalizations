import PartWeak
namespace GraphRegularity.Gate.Trial.Growth
open Partition
theorem g_Trial_Partition_setupCost {x y : Unary.Params → ℕ} (a : Poly x) (b : Poly y) :
    Poly (fun p => setupCost (x p) (y p)) :=
  g_Trial_Box_join
    (Handoff.Price.plug (s:=fun p : Unary.Params => p.1+p.2.1+p.2.2) Size.planG.2 a b (constant 0))
    (g_Trial_Box_join
      (Handoff.Price.plug (s:=fun p : Unary.Params => p.1+p.2.1+p.2.2) Size.headG.2 a b (constant 0)) b)
end GraphRegularity.Gate.Trial.Growth
