import LightEFTSpanners.CorrectedPackingFlow
open LightEFTSpanners.Pack

def parallel : Net (Fin 4) ℕ := fun e =>
  if e == 0 then (0,1) else if e == 1 then (1,0) else
  if e == 2 then (1,2) else if e == 3 then (2,0) else (3,3)

#guard joined parallel {0,1} 2 0 1
#guard !(joined parallel {0,1} 3 0 1)
#guard joined parallel {0,1,2,3} 2 0 2
#guard !(joined parallel {0,1,2,3,4} 1 0 3)
#guard canSpan parallel {0,2} 3
#guard !(canSpan parallel {0} 3)
#guard canSpan parallel ∅ 4

def runExample (D : Finset ℕ) (k : ℕ) := paint D (List.range 5) (canSpan parallel) k

#guard (block {0,1} (runExample {0,1} 1)).card == 2
#guard (block {0,1} (runExample {0,1} 2)).card == 0
#guard (runExample {0,1} 2).tree 0 != (runExample {0,1} 2).tree 1
#guard (block {4} (runExample {4} 2)).card == 1
#guard (block ∅ (runExample ∅ 1)).card == 0
#guard (block {0,2,3} (runExample {0,2,3} 1)).card == 3
#guard (incident parallel {0,1,2,3,4} 3).card == 0
