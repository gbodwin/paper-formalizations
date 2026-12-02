import DirectedFlowCutGap.PaidCanonicalSlotsRom

open DirectedFlowCutGap DispatchCore BinaryArithmetic

deriving instance BEq for Register
deriving instance BEq for Recipe
deriving instance BEq for Instruction

def main : IO Unit := do
  let boundaries : List (Fin 13384) := [0,55,56,63,64,65,13381,13382,13383]
  let mut fees := 0
  for slot in boundaries do
    let compiled := MeasuredCanonicalSlot.compile slot
    let reference := NaturalDispatchRefinement.encode (PhysicalSourceDispatch.program slot)
    unless NaturalDispatchRefinement.encode compiled.1 == reference &&
        compiled.2 ≤ MeasuredCanonicalSlot.budget do
      throw (IO.userError s!"compiler slot {slot.val} changed its instruction or exceeded its fee bound")
    fees := fees + compiled.2
  let generated := PaidCanonicalSlotsRom.source
  unless generated.1 == CanonicalInstructionRom.source && generated.2 ≤ PaidCanonicalSlotsRom.budget do
    throw (IO.userError "paid compiler routing changed the canonical instruction string")
  let tape : Bits := [true,false,true,false]
  let checked := PaidCanonicalSlotsRom.run 1 0 tape
  let some result := checked.1 | throw (IO.userError "the paid executable did not load the canonical program")
  unless result.ticks == 0 && decide (result.reason = .fuel) && result.state.source == tape do
    throw (IO.userError "the paid program changed the reached state or unread tape")
  IO.println s!"PASS reached compiler checks at nine boundary slots, sample charges {fees}, {generated.1.length} identical canonical bits, reserved writer fee {generated.2}, zero-fuel total {checked.2}"
