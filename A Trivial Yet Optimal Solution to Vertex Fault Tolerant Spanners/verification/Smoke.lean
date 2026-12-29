import VFTSpanners.Exhaustive

open VFTSpanners
#guard (faultList (List.range 0) 3).length == 1
#guard (faultList (List.range 6) 0).length == 1
#guard (faultList (List.range 6) 12).length == 64
#guard (eagerQueries (List.range 6) 3 (fun F => decide (F.card = 2))).length == 42
#guard (eagerQueries (List.range 6) 3 (fun F => decide (F.card = 2))).count true == 15
#eval (List.range 9).map (fun f => (faultList (List.range 8) f).length)
