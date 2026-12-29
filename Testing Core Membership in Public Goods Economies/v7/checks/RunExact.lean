import PublicGoods
set_option autoImplicit false
open PublicGoods.Exact

def swapData : Data 2 0 := fun i _ => ⟨0, fun j => if i = j then 0 else 1⟩
def peakData : Data 1 1 := fun _ j =>
  if j = 0 then ⟨0,fun _ => 2⟩ else ⟨2,fun _ => -2⟩
def mixedData : Data 2 1 := fun i j =>
  if i = 1 then ⟨0, fun _ => 1/2⟩
  else if j = 0 then ⟨1/6,fun t => if t = 0 then 2/3 else 1/6⟩
  else ⟨5/6,fun t => if t = 0 then -2/3 else 1/6⟩
def jointData : Data 3 1 := fun i j =>
  if i = 2 then ⟨0,fun _ => 1/3⟩
  else if j = 0 then ⟨1/8,fun t => if t = 2 then 1/16 else if t = i then 1/2 else 1/4⟩
  else ⟨5/8,fun t => if t = 2 then 1/16 else if t = i then -1/2 else 1/4⟩

def test {n k : ℕ} (name : String) (D : Data n k) (a : QV n)
    (expected : Option (List (Fin n) × ℚ)) : IO Unit := do
  let some r := run D a | throw (IO.userError s!"unexpected invalid {name}")
  let actual := r.finding.map fun w => (w.ids,w.value)
  unless actual == expected do throw (IO.userError s!"{name} returned {repr actual}")
  if let some w := r.finding then
    unless check D a w do throw (IO.userError s!"bad witness {name}")
    IO.println s!"{name} action {repr (List.ofFn w.point)}"
  IO.println s!"PASS {name} {repr actual}, {r.calls} gain calls, {r.volume} rows"

def main : IO Unit := do
  test "capped swap" swapData (fun i => if i = 0 then 0 else 1) none
  test "interior swap" swapData (fun _ => 1/2) (some ([0,1],1/2))
  test "tent optimum" peakData (fun _ => 1/2) none
  test "tent left" peakData 0 (some ([0],1))
  test "tent right" peakData 1 (some ([0],1))
  test "singleton" mixedData 1 (some ([0],1/6))
  test "partners" jointData 1 (some ([0,1],1/16))
  let c : QV 2 := fun i => if i = 0 then 0 else 1
  let s := stage swapData 1 c [0,1]
  unless s.value == -1 && s.point 0 == 0 do throw (IO.userError "stage")
  IO.println s!"PASS zero cap, gain {s.value}, {s.volume} rows"
  let bad : Data 1 0 := fun _ _ => ⟨0,fun _ => 2⟩
  let flat : Data 2 0 := fun _ _ => ⟨0,fun _ => 0⟩
  unless (run bad 0).isNone && (run flat 1).isNone &&
      (run swapData (fun _ => 4/3)).isNone do throw (IO.userError "input validation")
  unless !(check swapData 0 ⟨[0],1,1⟩) && !(check swapData 0 ⟨[0,1],1,3/2⟩) &&
      !(check swapData 0 ⟨[],0,1⟩) do throw (IO.userError "witness validation")
  IO.println "PASS invalid ranges, slope, reference, outsider, gain and empty coalition rejected"
