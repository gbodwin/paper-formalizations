import LightEFTSpanners.CorrectedHostRun

open LightEFTSpanners LightEFTSpanners.Raw.Hosts StoredForestHosts

def sample : Forests 4 2 :=
  fun i => if i.val = 0 then [(0,1),(1,2)] else [(2,3)]

#guard (indices sample).length == 5
#guard ((indices sample).map (code sample)).contains (0,0)
#guard ((indices sample).map (code sample)).contains (0,3)
#guard !((indices sample).map (code sample)).contains (0,1)
#guard (eligible sample s(0,2)).card == 1
#guard (eligible sample s(2,0)).card == 1
#guard (eligible sample s(2,3)).card == 1
#guard (eligible sample s(0,3)).card == 0
#guard (indices (fun _ : Fin 3 => ([] : Edges 0))).length == 0
