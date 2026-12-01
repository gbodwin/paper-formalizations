import DirectedFlowCutGap.DefaultFamilySampler

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let family : List ℕ := [11,22,33]
  let suffix : Bits := [true,false,true,false]
  let first := DefaultFamilySampler.draw family (by decide) ([true,true,true,true] ++ suffix)
  unless first == some ((11,true),(suffix,4)) do
    throw (IO.userError "bounded trial exhaustion did not return the first family member")
  IO.println "PASS two rejected words return the first cut and retain the literal four-bit suffix"
  let accepted := DefaultFamilySampler.draw family (by decide) ([true,false] ++ suffix)
  unless accepted == some ((22,false),(suffix,2)) do
    throw (IO.userError "a successful draw changed its selected item or unread tape")
  IO.println "PASS a successful first word returns the selected cut after exactly two reads"
  unless (DefaultFamilySampler.draw family (by decide) [true,true,true]).isNone do
    throw (IO.userError "genuine tape exhaustion produced a default prematurely")
  IO.println "PASS a missing bit remains a tape failure before the trial limit"
