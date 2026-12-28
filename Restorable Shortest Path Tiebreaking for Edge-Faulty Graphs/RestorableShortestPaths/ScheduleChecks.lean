import RestorableShortestPaths.NetworkSchedule

namespace RestorableShortestPaths.Schedule.Checks

def line : Padding.Flood.Ports 3 := ![{1},{0,2},{1}]
def wave : BlackBox.Program 3 2 Bool (Fin 2) where
  start _ v := v == 0
  send _ _ _ _ s := if s then some 1 else none
  update _ _ _ s inbox := s || (List.finRange 3).any (fun u => inbox u == some 1)
def ticks : BlackBox.Times 3 2 := fun j _ t => j.val+t

#guard Wire.parse (K := 6) (p := 2) (Wire.encode ((5 : Fin 6),some (1 : Fin 2))) == some (5,some 1)
#guard Wire.parse (K := 6) (p := 2) [] == none
#guard (Wire.send 2 (fun _ : Fin 5 => some (0 : Fin 2))).length == 2
#guard (Wire.run wave line ticks 2 2 2) 2 1 0 1 == some 1
#guard (Wire.run wave line ticks 2 2 1) 2 1 0 1 == none
#guard BlackBox.localState wave line (Wire.run wave line ticks 2 2 3) 1 2 2
#guard !BlackBox.localState wave line (Wire.run wave line ticks 2 0 3) 1 2 2

def pair : Padding.Flood.Ports 2 := ![{1},{0}]
def zeros : Private.Draw 2 (Parameters.degree 2 1 0) (Parameters.rawWidth 2 2 1 0 1) 0 :=
  (fun _ _ _ => false,fun _ _ => false)
#guard (Setup.layer (m := 2) (a := 1) (c := 0) (C := 1) pair ⟨0,by decide⟩ zeros 1 1 0).isSome
#guard Setup.number (Setup.Alpha 2 2 1 0 1 1) (Setup.layer (m := 2) (a := 1) (c := 0) (C := 1) pair ⟨0,by decide⟩ zeros 1 1 0) == 1
#guard Setup.number (Setup.Alpha 2 2 1 0 1 1) (Setup.layer (m := 2) (a := 1) (c := 0) (C := 1) pair ⟨0,by decide⟩ zeros 1 1 (Parameters.radius 2 1)) == 1
#guard Setup.layer (m := 2) (a := 1) (c := 0) (C := 1) pair ⟨0,by decide⟩ zeros 1 1 (Setup.stride 2 1 0 1) == none

end RestorableShortestPaths.Schedule.Checks

