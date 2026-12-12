import LightEFTSpanners.CorrectedMeasuredAlgorithms
open LightEFTSpanners Raw Binary Fair

def tiny : List (Row 3) := [⟨40,0,1,1/2⟩,⟨18,1,2,1/3⟩]
def sparse : List (Row 7) := [⟨3,0,1,7/4⟩]
def empty : List (Row 0) := []
def onZeros {n : ℕ} (a : Job n) :=
  (a.output (fun _ _ _ _ => ⟨0,by positivity⟩)).map fun ys => ys.map Row.id

#guard onZeros (two (exhaustive 0) empty 2 1 0 (1/3)) == some []
#guard onZeros (two (exhaustive 3) tiny 2 1 0 (1/3)) == some [40,18]
#guard onZeros (three (exhaustive 7) sparse 2 2 0 (1/3) 2) == some [3]
#guard enumeration tiny 4 == 0
#guard enumeration sparse 4 == 290
#guard (safeJob (exhaustive 3) (tiny++tiny) 4 2 1 1 1 (1/3) 0).isNone

def es : Hosts.Forests 3 1 := fun _ => [(0,1),(1,2)]
def keyOrder : List (Key 3) := [s(0,2)]
def blank : TapeWords (Fin 3) (Hosts.Index es) 2 3 1 := fun _ _ _ _ => 0
def rejected : TapeWords (Fin 3) (Hosts.Index es) 2 3 1 := fun _ _ _ _ => 7
def data := prepareTape 4 3 es keyOrder blank
#guard (compileTables 4 es).length == 1
#guard data.1
#guard !(prepareTape 4 3 es keyOrder rejected).1
#guard (prepareTape 4 3 es keyOrder rejected).2.2 == data.2.2
#guard data.2.1.length == 1
#guard (data.2.1.map fun a => a.items.length) == [1]

def trial (t : ℚ) :=
  let Q : Finset (Key 3) := {s(0,1),s(1,2)}
  let w := weights (fun _ : Key 3 => 1)
  let out := loop (Binary.width 3 4) 2 1 (flags Q) w (encode t) data.2.1
  get out.1 0 2
#guard trial 1
#guard !(trial 2)
#guard onZeros (two (exhaustive 7) sparse 2 1 0 (1/3)) == some [3]
