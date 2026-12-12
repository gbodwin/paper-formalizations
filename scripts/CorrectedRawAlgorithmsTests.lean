import LightEFTSpanners.CorrectedRawAlgorithms
open LightEFTSpanners Raw

def readZero {n : ℕ} (p : Plan n) : Option (List ℕ) :=
  (p.execute (fun _ _ _ _ => ⟨0,by positivity⟩)).map fun r => r.rows.map Row.id

def low : List (Row 3) := [⟨100,2,1,3/7⟩,⟨12,2,0,2⟩]
def splitGraph : List (Row 7) := [⟨9,2,3,1/5⟩]
def empty : List (Row 0) := []
def invalid : List (Row 3) := [⟨17,1,0,1⟩,⟨18,0,1,2⟩]
theorem lowOk : Valid low := by norm_num [Valid,low,Row.key,Sym2.eq_iff]
theorem splitOk : Valid splitGraph := by norm_num [Valid,splitGraph]

#guard (checked (reference 3) invalid 4 2 1 3 1 (1/2)).isNone
#guard (algorithmTwo empty (by decide) 2 1 1 (1/8)).bits == 0
#guard readZero (algorithmTwo empty (by decide) 2 1 1 (1/8)) == some []
#guard readZero (algorithmTwo low lowOk 2 1 1 (1/8)) == some [100,12]
#guard readZero (algorithmThree low lowOk 2 1 1 (1/8) 10) == some [100,12]
#guard extra (1/3) 2 == 0
#guard extra (2/3) 2 == 1
#guard extra (1/3) 3 == 1
#guard (algorithmTwo splitGraph splitOk 2 2 1 (1/4)).m == 128*7*7+1
#guard (algorithmTwo splitGraph splitOk 2 2 1 (1/4)).bits == 0
#guard readZero (algorithmTwo splitGraph splitOk 2 2 1 (1/4)) == some [9]
#guard readZero (algorithmThree splitGraph splitOk 2 2 1 (1/4) (1/3)) == some [9]
#guard (algorithmThree splitGraph splitOk 2 2 1 (1/4) (1/2)).m == 0
