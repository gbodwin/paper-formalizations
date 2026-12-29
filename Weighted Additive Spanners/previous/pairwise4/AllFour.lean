import AllFour.Json
open Lean
def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    match WA.Exec.Four.CLI.request s with
    | .ok value => IO.println value.compress
    | .error msg => IO.println (Json.mkObj [("error",toJson msg)]).compress
