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

def exercise {n k : ℕ} [NeZero n] (name : String) (D : Data n k) (a : QV n)
    (expected : Bool) : IO Unit := do
  let some r := validatedBatch D a | throw (IO.userError s!"invalid {name}")
  unless r.answer == expected && r.calls ≤ 3*n+2 do throw (IO.userError s!"{name} {repr r}")
  IO.println s!"PASS {name}, core {r.answer}, calls {r.calls} of {3*n+2}"

def reply {n k : ℕ} (name : String) (D : Data n k) (ids : List (Fin n)) (x : QV n) : IO Unit := do
  let buf := priceBuffer D ids x
  let w := loadMatrix buf
  let r := packQ ids w x
  unless priceCheck D ids x w && !(priceCheck D ids x 0) &&
      residualCheck ids w x r && !(residualCheck ids w x (r.1+1,r.2)) do
    throw (IO.userError s!"bad certificate {name}")
  IO.println s!"PASS {name}, matrix {repr (List.ofFn fun i => List.ofFn (w i))}, residual {repr (r.1,List.ofFn r.2)}"

def main : IO Unit := do
  exercise "zero reference" swapData 0 false
  exercise "capped swap" swapData (fun i => if i = 0 then 0 else 1) true
  exercise "interior swap" swapData (fun _ => 1/2) false
  exercise "tent optimum" peakData (fun _ => 1/2) true
  exercise "tent right" peakData 1 false
  exercise "singleton" mixedData 1 false
  exercise "floor" (n := 1) (k := 0) (fun _ _ => ⟨1,fun _ => -1⟩) 1 false
  reply "zero-cap price" swapData [0,1] (fun i => if i = 0 then 0 else 1)
  reply "inactive agent" swapData [1] (fun i => if i = 0 then 0 else 1)
  reply "tied pieces" peakData [0] (fun _ => 1/2)
  reply "mixed" mixedData [0,1] 1
  reply "balanced" (k := 0) (fun i _ => ⟨1/2,fun j => if i = j then -1/2 else 1/2⟩) ([0,1] : List (Fin 2)) 1
  exercise "partners" jointData 1 false
  reply "partners" jointData [0,1,2] 1
  let flat : Data 2 0 := fun _ _ => ⟨0,fun _ => 0⟩
  unless (validatedBatch flat 0).isNone do throw (IO.userError "invalid input")
  IO.println "PASS invalid table rejected"
