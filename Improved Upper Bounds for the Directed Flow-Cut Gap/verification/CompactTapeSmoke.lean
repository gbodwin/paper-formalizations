import DirectedFlowCutGap.CompactCopiedIO
import DirectedFlowCutGap.CompactTapeRequest

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let mut seen := 0
  let mut largest := 0
  for n in [0,1,2,3,4,7,8,15,16,31,32,64] do
    let s := (List.range n).map (fun i => i % 2 == 1)
    for κ in [0,1,2,3,8,17,257,2^64] do
      for extra in [0,3] do
        let word := κ.bits ++ List.replicate extra false
        let req := CompactTapeRequest.request s word
        unless value req.1 == CompactTapeBudget.allowance (n+κ) && req.2 > 0 do
          throw (IO.userError "tape request mismatch")
        largest := max largest (value req.1).size
        seen := seen+1
  IO.println s!"PASS {seen} binary requests, largest result has {largest} significant bits"
  for n in [0,1,2,5,256] do
    let s := List.replicate n true
    let t := List.replicate (n+3) false
    let reject := CompactCopiedIO.run (fun _ _ => (none,7)) s t
    let ok := CompactCopiedIO.run (fun a b => (some (a++b),7)) s t
    unless reject == (none,7+4*(s.length+t.length)+8) &&
        ok == (some (s++t),7+8*(s.length+t.length)+9) do
      throw (IO.userError "copy charge or output mismatch")
  IO.println "PASS 5 failed and 5 successful calls with mock payloads"
