import SubsetFT
open SubsetFT.Comb
#eval emit 8
#eval failure (n := 8) true false 2
#eval failure (n := 8) false true 2
#eval failure (n := 8) false true 3
open SubsetFT.Rect
def diamond : Matrix 5 := fun a b =>
  [(0,1),(0,2),(1,3),(2,3),(1,2)].contains (a.val,b.val)
def undiamond : Matrix 5 := fun a b => diamond a b || diamond b a
#eval output true diamond [0,4] [3,4]
#eval output false undiamond [0] [3]
#eval output true diamond [] [3]
#guard test diamond [0,4] [3,4] (output true diamond [0,4] [3,4])
#guard !(test diamond [0] [3] [(0,1),(1,3)])
#guard test undiamond [0] [3] (output false undiamond [0] [3])
