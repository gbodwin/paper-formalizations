import RestorableShortestPaths.CoreLemma36
open RestorableShortestPaths Distributed
private def diamond : Inputs 4 := fun x =>
  if x = 0 then [(1,7),(2,8)] else if x = 1 then [(0,7),(3,8)] else
  if x = 2 then [(0,8),(3,5)] else [(1,8),(2,5)]
#guard live diamond 6 {0} 1 3 0 == none
#guard live diamond 6 {0} 2 3 0 == some ⟨2,13,some 2⟩
#guard live diamond 6 {0,3} 3 3 0 == some ⟨2,13,some 2⟩
#guard live diamond 6 {0,3} 3 0 3 == some ⟨2,13,some 2⟩
#guard live diamond 6 {0,3} 3 0 1 == none
#guard heard diamond 6 {0} 3 2 3 == true
#guard heard diamond 6 {0} 3 1 3 == false
#guard (sentSlots diamond 6 {0,3} 3 4).card == 2
#guard readPacket 4 6 (wire (⟨0,4,63⟩ : Packet 4 6)) == some ⟨0,4,63⟩

#guard readPacket 4 35 (wire (⟨1,3,2^34+1⟩ : Packet 4 35)) == some ⟨1,3,2^34+1⟩
#guard Label.readID 4 [true] == none
