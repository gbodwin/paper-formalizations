import LightEFTSpanners.CorrectedFairTape

/-! Standalone executable checks. The library has no dependency on these examples. -/
open LightEFTSpanners.Fair

def counts (f b : ℕ) :=
  let all := List.finRange (2^b)
  let accepted := all.filter (toss f b).ok
  ((accepted.filter (toss f b).value).length, accepted.length, all.length)

#guard counts 3 3 == (2,6,8)
#guard counts 4 3 == (2,8,8)
#guard counts 5 4 == (3,15,16)
#guard counts 9 3 == (0,0,8)
#guard counts 2 1 == (1,2,2)

def order : List (Sym2 (Fin 3)) := [s(0,1),s(1,2)]
def decoder := decode (Fin 1) 3 1 3 order
def testTape : TapeWords (Fin 3) (Fin 1) 1 3 order.length :=
  fun i _ _ _ => if i.val = 0 then 1 else 5
#guard decoder.ok testTape
#guard !(decoder.ok (fun _ _ _ _ => 7))
#guard (decoder.value testTape s(0,1) 0 0).card == 6
#guard (decoder.value testTape s(1,2) 0 0).card == 0
#guard (decoder.value testTape s(0,2) 0 0).card == 0
#eval counts 3 3
