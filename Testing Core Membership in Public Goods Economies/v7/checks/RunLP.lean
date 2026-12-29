import PublicGoods
set_option autoImplicit false
open PublicGoods.Exact PublicGoods.Exact.Bits

def tent : Data 1 1 := fun _ j =>
  if j = 0 then ⟨0,fun _ => 2⟩ else ⟨2,fun _ => -2⟩

/-- Handwritten tickets just for two single-agent examples. -/
def exampleProvider (broken : Bool) : Provider := fun {d} L =>
  let r := L.length
  let atPeak := (L.head?.map (fun p => p.2.bias)).getD 0 == -1
  let lastStage := (L.head?.map (fun p => p.2.coeff)).getD 0
  let full := (List.finRange d).any fun i => lastStage i == 1
  let z := if r == 1 then (L.head?.map (fun p => p.2.bias)).getD 0
    else if r == 3 && !atPeak then 1 else 0
  let w : Id L → ℚ := fun i =>
    if r == 1 || r == 5 then (if i.val == 0 then 1 else 0)
    else if i.val < 2 then 1/2 else 0
  let x : QV d := fun _ => if r == 5 then 0 else if full then 1 else 1/2
  ⟨x,z,w,if broken && r == 5 then (fun _ => 1) else 0⟩

def audit {d : ℕ} (name : String) (L : Job d) (u : Ticket L) (b : ℕ) : IO Unit := do
  let a := Work.measured b L u
  unless a.1 && shortCheck b L u && a.2 == compareCost d L.length do
    throw (IO.userError s!"failed {name}")
  let bad := { u with z := u.z+1 }
  unless !(shortCheck b L bad) && !(shortCheck b L {u with w := 0}) do
    throw (IO.userError s!"accepted a corrupt certificate for {name}")
  IO.println s!"PASS {name}, dimension {d}, rows {L.length}, charges {a.2}, budget {bits d L.length b}"

def main : IO Unit := do
  let f : Provider := exampleProvider false
  let a : QV 1 := fun _ => 1/2
  let l := floorJob tent a
  audit "floor" l (f l) (floorWidth 1 2)
  let g := gainJob tent a a [0]
  audit "gain" g (f g) (gainWidth 1 2)
  let p := priceJob tent [0] a
  audit "price" p (f p) (pb 1 1 2)
  let w := decode (grid tent [0] a) (f p)
  let q := packJob [0] w a
  audit "residual" q (f q) (rb 1 1 2)
  let l0 := rangeJob tent 0
  audit "validation" l0 (f l0) 3
  let some u := complete (exampleProvider false) 2 tent a | throw (IO.userError "peak validation")
  unless u.verified && u.answer && u.calls == 5 && u.volume ≤ communication 1 1 2 do
    throw (IO.userError "peak")
  IO.println s!"PASS peak {repr u}"
  let some v := complete (exampleProvider false) 2 tent 0 | throw (IO.userError "left validation")
  unless v.verified && !v.answer && v.calls == 2 do throw (IO.userError "left")
  IO.println s!"PASS left {repr v}"
  let some r := complete (exampleProvider true) 2 tent a | throw (IO.userError "corruption")
  unless !r.verified do throw (IO.userError "corruption went undetected")
  IO.println "PASS bad residual detected"
  let D : Data 2 0 := fun i _ => ⟨1/2,fun j => if i = j then -1/2 else 1/2⟩
  let m := priceJob D [0,1] 1
  let t : Ticket m := ⟨1,0,fun i => if i.val < 2 then 1/3 else 1/6,0⟩
  audit "four prices" m t (pb 2 0 1)
  let W := decode (grid D [0,1] 1) t
  unless W 0 1 == 1/6 && W 1 1 == 1/3 do throw (IO.userError "wrong matrix")
  let s := packJob [0,1] W 1
  audit "balanced reduction" s ⟨0,0,fun i => if i.val == 0 then 1 else 0,0⟩ (rb 2 0 1)
  for j in List.range 32 do
    unless decide (Small j ((2:ℚ)^j)) && !(decide (Small j ((2:ℚ)^j+1))) &&
        decide (Small j (1/(2:ℚ)^j)) && !(decide (Small j (1/((2:ℚ)^j+1)))) do
      throw (IO.userError "size threshold")
  IO.println "PASS 32 numerator and denominator thresholds"
