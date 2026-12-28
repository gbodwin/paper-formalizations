import RestorableShortestPaths.CoreCorollary9
open RestorableShortestPaths Distributed Sample
#guard (centers (fun i : Fin 8 => (⟨i.val%3,by omega⟩ : Fin 3))).card == 3
#guard attach ([1,2,3] : List (Fin 4)) (bit {1,3}) 1 == {1,3}
#guard attach ([1,2,3] : List (Fin 4)) (bit {1}) 1 == {1,2,3}
#guard (overloaded 3 1 (Finset.univ : Finset (Fin 3))).card == 7
#guard (misses 3 (Finset.univ : Finset (Fin 3))).card == 8
