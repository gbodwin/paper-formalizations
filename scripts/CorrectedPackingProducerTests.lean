import LightEFTSpanners.CorrectedPackingProducer
open LightEFTSpanners LightEFTSpanners.Raw
def rawExample : List (Row 5) :=
  [⟨7,0,1,1⟩,⟨8,1,2,1⟩,⟨11,2,3,1⟩,⟨12,3,0,1⟩,⟨17,0,2,2⟩]

def cycleKeys : Finset (Key 5) := {s(0,1),s(1,2),s(2,3),s(3,0)}
#guard validate rawExample
@[noinline] def validateTable (t : Pack.Memo (Fin 2) (Hosts.Edges 5)) :=
  Reference.packingTest rawExample cycleKeys (Pack.read t)
#guard validateTable (Pack.outputTable rawExample cycleKeys 1)
#guard (Pack.produce rawExample cycleKeys 1 0).length == 3
#guard (Pack.produce rawExample cycleKeys 1 1).length == 3
#guard Reference.packingTest ([] : List (Row 0)) ∅ (Pack.produce [] ∅ 0)
#guard Reference.packingTest ([] : List (Row 3)) ∅ (Pack.produce [] ∅ 2)
