import LightEFTSpanners.CorrectedPackingDescent
open LightEFTSpanners.Pack

def routes : Net (Fin 6) ℕ := fun e =>
  if h : e < 4 then (0,⟨e+1,by omega⟩) else
  if h : e < 8 then (⟨e-3,by omega⟩,5) else (2,2)

def selectedRoutes := allocate routes (List.range 8) 2
#guard joined routes (List.range 8).toFinset 4 0 5
#guard !(joined routes (List.range 8).toFinset 4 0 1)
#guard joined routes (selectedRoutes 0) 1 0 5
#guard joined routes (selectedRoutes 1) 1 0 5
#guard decide (Disjoint (selectedRoutes 0) (selectedRoutes 1))

def twin : Net (Fin 3) ℕ := fun e =>
  if e < 2 then (0,1) else if e < 4 then (1,2) else (2,0)
def bundles := allocate twin (List.range 6) 2
#guard joined twin (bundles 0) 1 0 1
#guard joined twin (bundles 0) 1 0 2
#guard joined twin (bundles 1) 1 0 1
#guard joined twin (bundles 1) 1 0 2
#guard decide (Disjoint (bundles 0) (bundles 1))
#guard (allocate twin [] 1 0).card == 0
