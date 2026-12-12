import LightEFTSpanners.CorrectedBoundedFlow
open LightEFTSpanners.Flow

def network : Capacity 6 :=
  let edges : Arcs 6 := [(0,1),(0,2),(1,3),(1,4),(2,3),(3,5),(4,5)]
  tabulate fun u v => if (u,v) ∈ edges then 1 else 0

#guard reaches network 0 5 0
#guard reaches network 0 5 2
#guard !(reaches network 0 5 3)
#guard !(reaches network 5 0 1)
#guard (run network 0 5 8).1 == 2
#guard atCell (run network 0 5 1).2 1 3 == 1
#guard atCell (run network 0 5 2).2 1 3 == 0
#guard atCell (run network 0 5 2).2 3 2 == -1
#guard cutValue network (separator (residual network (run network 0 5 3).2) 5) == 2

def bottleneck : Capacity 3 :=
  tabulate fun u v => if (u,v) = (0,1) then 7 else if (u,v) = (1,2) then 3 else 0

#guard reaches bottleneck 0 2 3
#guard !(reaches bottleneck 0 2 4)
#guard reaches bottleneck 0 1 7
#guard reaches (tabulate fun _ _ : V 1 => 0) 0 0 3
