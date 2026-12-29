import PublicGoods
set_option autoImplicit false
open PublicGoods.Exact

def demo (q : ℚ) : Data 3 1 := fun i j =>
  if i = 2 then ⟨0,fun _ => 1/3⟩
  else if j = 0 then ⟨1/8,fun t => if t = 2 then q/64 else if t = i then 1/2 else 1/4⟩
  else ⟨5/8,fun t => if t = 2 then q/64 else if t = i then -1/2 else 1/4⟩

def main : IO Unit := do
  for i in List.range 16 do
    let q := i + 1
    let D := demo q
    let some r := run D 1 | throw (IO.userError "validation failed")
    let mut volume := 0
    for ids in (teams 3).take r.calls do
      let g := gain D 1 ids
      volume := volume + g.volume
      let labels := String.intercalate ", " (ids.map fun j => toString (j.val+1))
      let x := String.intercalate ", " ((List.ofFn g.point).map toString)
      IO.println s!"{q}|{labels}|{g.value}|({x})|{g.volume}"
    unless volume == r.volume do throw (IO.userError "volume mismatch")
    unless r.finding.isSome == decide (q < 8) do throw (IO.userError "threshold mismatch")
