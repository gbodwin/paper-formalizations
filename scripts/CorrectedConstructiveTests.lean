import LightEFTSpanners.CorrectedTheorem13Runtime

open LightEFTSpanners Raw Binary

def only : List (Fin 1) := [0]
def pos : Fin 1 → Fin 1 → ℤ := fun _ _ => 7
def neg : Fin 1 → Fin 1 → ℤ := fun _ _ => -9
def opposite : Fin 2 → Fin 1 → ℤ := fun j _ => if j = 0 then 3 else -5
#guard StrictLP.unitSize pos == 7
#guard StrictLP.unitSize opposite == 15
#guard StrictLP.scaled opposite 1 0 == -15
#guard StrictLP.grid 8 5 (fun _ : Fin 1 => -3) 0 == -5
#guard (StrictLP.trail pos 2).length == 1
#guard (StrictLP.trail opposite 6).length == 6
#guard (StrictLP.Meter.step only only pos 2).1.isNone
#guard (StrictLP.Meter.step only only neg 2).1.isNone
#guard (StrictLP.Meter.step only [0,1] opposite 2).1.isSome
#guard (StrictLP.Meter.run only only 1 pos).1
#guard !(StrictLP.Meter.run only [0,1] 2 opposite).1
#guard !(StrictLP.Meter.run only only 1 (fun _ _ => 0)).1
#guard (StrictLP.Meter.check only 0 1 2 []).1
#guard !(StrictLP.Meter.check only 0 2 2 [fun _ => -2]).1

def tiny : List (Row 3) := [⟨40,0,1,1/2⟩,⟨18,1,2,1/3⟩]
def noneSeven : List (Row 7) := []
def onZeros {n : ℕ} (a : Job n) :=
  (a.output (fun _ _ _ _ => ⟨0,by positivity⟩)).map fun ys => ys.map Row.id
#guard (SeedMatrix.columns 3).length == 91
#guard SeedBudget.integer tiny s(0,1) == 3
#guard SeedBudget.integer tiny s(1,2) == 2
#guard SeedMatrix.Meter.top tiny == 10
#guard (SeedMatrix.Meter.machine 7 noneSeven 4).1.1.card == 0
#guard onZeros (Binary.algorithmTwo tiny 2 1 0 (1/3)) == some [40,18]
#guard onZeros (Binary.algorithmThree tiny 2 1 0 (1/3) (1/4)) == some [40,18]
#guard onZeros (Binary.algorithmTwo noneSeven 2 1 0 (1/3)) == some []
#guard onZeros (Binary.algorithmThree noneSeven 2 1 0 (1/3) (1/4)) == some []

-- Empty active job with large confidence. Both calls of width have zero slots.
#guard Fair.width 7 2 (2^40) 0 == 1
#guard Fair.width 7 2 3 1 == 13
#guard (Binary.algorithmTwo noneSeven 2 1 10000 (1/3)).w == 1
#guard Binary.precision noneSeven 2 1 10000 (1/3) 0 == 33
#guard onZeros (Binary.algorithmTwo noneSeven 2 1 10000 (1/3)) == some []

def thinSeven : List (Row 7) := [⟨83,0,1,7/9⟩]
#guard (SeedMatrix.Meter.machine 7 thinSeven 4).1.1 == keys thinSeven
#guard onZeros (Binary.algorithmTwo thinSeven 2 1 0 (1/3)) == some [83]
#guard onZeros (Binary.algorithmThree thinSeven 2 1 0 (1/3) (1/4)) == some [83]

def wordBits : Fair.Bits 3 := fun i => if i = 1 then 0 else 1
#guard ((Fair.asWord 3).value wordBits).val == 5
#guard ((Fair.asWord 0).value (fun _ => 0)).val == 0
#guard ((Fair.toss 3 3).ok ((Fair.asWord 3).value wordBits))
#guard !((Fair.toss 3 3).ok ((Fair.asWord 3).value (fun _ => 1)))
#guard !(validate (tiny ++ tiny))
#guard (safeJob (producers 3) (tiny++tiny) 4 2 1 1 0 (1/3) 0).isNone

def largeF : ℕ := 2^512+1
#guard extra (1/3) 2 == 0
#guard extra (3/4) 2 == 1
#guard extra (1/3) largeF == largeF/3
#guard (Binary.algorithmTwo thinSeven largeF 1 1 (1/3)).w == 0
#guard (Binary.algorithmThree thinSeven 2 1 1 (1/3) (2^512)).w == 0
#guard onZeros (Binary.algorithmTwo thinSeven largeF 1 1 (1/3)) == some [83]
#guard onZeros (Binary.algorithmThree thinSeven 2 1 1 (1/3) (2^512)) == some [83]

#print axioms LightEFTSpanners.Raw.Binary.end_to_end
#print axioms LightEFTSpanners.Raw.Binary.end_to_end_bits
#print axioms LightEFTSpanners.Raw.Binary.theorem13_runtime
