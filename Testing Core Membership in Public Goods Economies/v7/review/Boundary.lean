import PublicGoods
set_option autoImplicit false
open PublicGoods.Exact PublicGoods.Exact.Bits

/-- Handwritten tickets for a particular swap economy, without a global solver promise. -/
def supplied (fault : Nat) : Provider := fun {d} L =>
  let m := L.length
  let atom : ℕ → Id L → ℚ := fun i j => if j.val == i then 1 else 0
  let a : QV d := fun j => if j.val == 1 then 1 else 0
  if d == 4 then
    -- The tag (1,0) gives an identically zero margin.
    ⟨1,0,atom (if m == 4 then 3 else 0),0⟩
  else if m == 1 then
    ⟨1,0,atom 0,if fault == 1 then 0 else (L.head?.map (fun e => e.2.coeff)).getD 0⟩
  else if m == 2 then ⟨0,0,atom 1,0⟩
  else if m == 4 then ⟨a,0,atom 0,a⟩
  else if m == 3 then ⟨a,0,atom 0 + atom 1,0⟩
  else if m == 9 then
    -- The zero second diagonal locks y₁ = 1. Its lower-bound row is index 4.
    ⟨if fault == 2 then 0 else a,-1,atom 0 + atom 4,0⟩
  else ⟨0,0,atom 0,0⟩

def swapTable : Data 2 0 := fun i _ => ⟨0,fun j => if i = j then 0 else 1⟩
def ref : QV 2 := fun j => if j = 1 then 1 else 0

def inspectJob {d : ℕ} (L : Job d) : IO Unit := do
  let t := supplied 0 L
  IO.println s!"{d}x{L.length}: {checkLP L t}"
  if !(checkLP L t) then
    for i in List.finRange L.length do
      let r := L.get i
      IO.println s!"{i} {r.1} {r.2.bias} {(List.finRange d).map r.2.coeff} {t.w i}"

def main : IO Unit := do
  inspectJob (floorJob swapTable ref)
  for ids in [[0,1],[1]] do
    inspectJob (gainJob swapTable ref ref ids)
    let j := priceJob swapTable ids ref
    inspectJob j
    inspectJob (packJob ids (decode (grid swapTable ids ref) (supplied 0 j)) ref)
  let some r := complete (supplied 0) 0 swapTable ref | throw (IO.userError "range")
  unless r.verified && r.answer && r.calls == 8 && r.volume ≤ communication 2 0 0 do
    throw (IO.userError s!"swap {repr r}")
  IO.println s!"PASS (0,1), b=0, two rounds, tied optima and zero cap {repr r}"
  let L := priceJob swapTable [0,1] ref
  let w := decode (grid swapTable [0,1] ref) (supplied 0 L)
  let p := packJob [0,1] w ref
  let y := supplied 0 p
  unless w 1 0 == 1 && w 0 0 == 0 && w 1 1 == 0 &&
      y.x 0 == 0 && y.x 1 == 1 && nextIds y.x == [1] && checkLP p y do
    throw (IO.userError "lock")
  IO.println "PASS purely off-diagonal price locks positive residual, support becomes {1}"
  unless (complete (supplied 1) 0 swapTable ref).isNone do
    throw (IO.userError "invalid upper range ticket passed")
  IO.println "PASS corrupt validation ticket rejected"
  let some bad := complete (supplied 2) 0 swapTable ref | throw (IO.userError "validation")
  unless !bad.verified && !checkLP p (supplied 2 p) do
    throw (IO.userError "invalid zero residual passed")
  IO.println "PASS corrupt locked coordinate rejected"
  let t := supplied 0 L
  unless !checkLP L {t with x := 0} do throw (IO.userError "bad price point passed")
  IO.println "PASS dual bound with infeasible price point rejected"
  let u := {t with x := fun i => if i.val == 0 then 1/3 else 1}
  unless checkLP L u && shortCheck (pb 2 0 0) L u do
    throw (IO.userError "degenerate choice")
  IO.println "PASS alternate optimum at a zero cap"
