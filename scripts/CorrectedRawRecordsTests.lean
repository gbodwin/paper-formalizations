import LightEFTSpanners.CorrectedRawRecords

/-! Executable regression checks only. The proof library never imports this script. -/
open LightEFTSpanners.Raw

-- Two components, arbitrary non-contiguous IDs and a tie across components.
def rows : List (Row 6) :=
  [⟨98,0,1,3/2⟩, ⟨7,3,4,1/3⟩, ⟨17,1,2,3/2⟩, ⟨66,4,5,2⟩]

#guard validate rows
#guard (prepare [] rows).1.map Row.id == [66,98,17,7]
#guard (prepare [] rows).1.map Row.weight == [2,3/2,3/2,1/3]
#guard (prepare [s(1,0)] rows).1.map Row.id == [66,17,7]
#guard (candidates rows (rows.map Row.key)).1.isEmpty
#guard (candidates (n := 0) [] []).1.isEmpty
#guard validate (n := 0) []
#guard !(validate (⟨98,2,0,1⟩ :: rows))
#guard !(validate (⟨28,2,1,1⟩ :: rows))
#guard !(validate (⟨42,2,2,1⟩ :: rows))
#guard !(validate (⟨42,2,0,0⟩ :: rows))
#guard !(validate (⟨42,2,0,-1⟩ :: rows))
#guard weight rows s(4,3) == 1/3
#guard weight rows s(0,4) == 0
#eval (prepare [] rows).1.map Row.id
#eval (candidates rows []).2
