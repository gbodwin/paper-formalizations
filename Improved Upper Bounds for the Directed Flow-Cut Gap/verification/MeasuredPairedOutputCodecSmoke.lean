import DirectedFlowCutGap.MeasuredPairedOutputCodec

open DirectedFlowCutGap BinaryArithmetic AddressedFractionalWires
open MeasuredPairedOutputCodec

def main : IO Unit := do
  let tape : Bits := [false,true,false,true]
  let encodedVertex := vertex (⟨3,.cut #v[false,true,false],tape⟩ : VertexOutput)
  match readVertex encodedVertex.1 with
  | some ⟨3,.cut mask,rest⟩ =>
    unless mask.toList == [false,true,false] && rest == tape && encodedVertex.2 ≤ budget 3 do
      throw (IO.userError "vertex mask encoding changed a bit, tape or charge")
  | _ => throw (IO.userError "missing vertex mask")
  match readVertex (vertex (⟨3,.infeasible (0,2),tape⟩ : VertexOutput)).1 with
  | some ⟨3,.infeasible (s,t),rest⟩ =>
    unless s.val == 0 && t.val == 2 && rest == tape do
      throw (IO.userError "vertex witness encoding changed its labels or tape")
  | _ => throw (IO.userError "missing vertex witness")
  match readVertex (vertex (⟨0,.invalid,tape⟩ : VertexOutput)).1 with
  | some ⟨0,.invalid,rest⟩ => unless rest == tape do throw (IO.userError "vertex invalid changed tape")
  | _ => throw (IO.userError "missing vertex invalid tag")
  let encodedEdge := edge (⟨2,.cut #v[#v[false,true],#v[false,false]],tape⟩ : EdgeOutput)
  match readEdge encodedEdge.1 with
  | some ⟨2,.cut mask,rest⟩ =>
    unless mask.toList.map Vector.toList == [[false,true],[false,false]] && rest == tape && encodedEdge.2 ≤ budget 2 do
      throw (IO.userError "edge mask encoding changed a bit, tape or charge")
  | _ => throw (IO.userError "missing edge mask")
  match readEdge (edge (⟨2,.infeasible (some (0,1)),tape⟩ : EdgeOutput)).1 with
  | some ⟨2,.infeasible (some (s,t)),rest⟩ =>
    unless s.val == 0 && t.val == 1 && rest == tape do
      throw (IO.userError "edge witness encoding changed its labels or tape")
  | _ => throw (IO.userError "missing edge witness")
  match readEdge (edge (⟨0,.infeasible none,tape⟩ : EdgeOutput)).1 with
  | some ⟨0,.infeasible none,rest⟩ => unless rest == tape do throw (IO.userError "absent witness changed tape")
  | _ => throw (IO.userError "missing absent edge witness tag")
  match readEdge (edge (⟨0,.invalid,tape⟩ : EdgeOutput)).1 with
  | some ⟨0,.invalid,rest⟩ => unless rest == tape do throw (IO.userError "edge invalid changed tape")
  | _ => throw (IO.userError "missing edge invalid tag")
  unless (readVertex []).isNone && (readEdge [false,true]).isNone do
    throw (IO.userError "the output reader accepted a truncated frame")
  IO.println s!"PASS both solver output masks and witness tags, exact unread tape, charges {encodedVertex.2} and {encodedEdge.2}"
