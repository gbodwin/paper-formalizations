import LightEFTSpanners.CorrectedExactPacking
open LightEFTSpanners Raw Raw.Reference Raw.Hosts

def triangle : List (Row 4) := [⟨9,0,1,1/2⟩,⟨3,2,0,2⟩,⟨5,1,2,1⟩]
def cheap := (exactSeed triangle 0).1
#guard validate triangle
#guard cheap.card == 2
#guard cost triangle cheap == 3/2
#guard (restrictRows triangle cheap).map Row.id == [9,5]
#guard !(feasible triangle 1 cheap)
#guard (exactSeed triangle 1).1.card == 3
#guard (exactSeed ([] : List (Row 0)) 2).1.card == 0
#guard packingTest triangle cheap (pack triangle cheap 0)
#guard !(packingTest triangle cheap (fun _ : Fin 1 => []))
#guard !(packingTest triangle (keys triangle) (fun _ : Fin 1 => pairs triangle))
#guard !(packingTest triangle (keys triangle) (fun _ : Fin 3 => [(0,1)]))
#guard packingTest triangle (keys triangle) (fun _ : Fin 2 => [(0,1)])
#guard (packOptions triangle 1).length == 64
