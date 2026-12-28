import RestorableShortestPaths.CoreTheorem29

/-! Executable boundary cases for the single-pair and subset algorithms. -/

namespace RestorableShortestPaths.BFS.Examples

private def edges : Route (Fin 7) :=
  [(0,1),(1,2),(2,3),(3,0),(3,4),(4,2),(4,5)]

private def sources : List (Fin 7) := [0,2,5,6]

private def answers := algorithm1 7 edges sources

-- The cycle has two equally short routes. A bridge failure disconnects
-- vertex 5, and vertex 6 starts isolated. The edge (3,4) need not appear
-- on a chosen shortest 0 to 2 route. The loop and nonedge are inactive.
#guard query answers 0 2 (0,1) == some (some 2)
#guard query answers 0 2 (1,0) == some (some 2)
#guard query answers 0 2 (3,4) == some (some 2)
#guard query answers 0 2 (0,0) == some (some 2)
#guard query answers 0 2 (0,6) == some (some 2)
#guard query answers 0 5 (4,5) == some none
#guard query answers 5 0 (5,4) == some none
#guard query answers 0 6 (0,1) == some none
#guard query answers 6 6 (4,5) == some (some 0)
#guard query answers 1 2 (0,1) == none
#guard query (algorithm1 7 edges []) 0 0 (0,1) == none
#guard query (algorithm1 7 edges [0,0,2]) 0 2 (1,2) == some (some 2)
#guard (materialize answers sources edges).length == 112
#guard (report 7 edges 0 5).length == 7
#guard (single 7 edges 2 4).ask (2,4) == some 2
#guard (single 7 edges 2 4).ask (3,4) == some 1
#guard (single 7 edges 5 6).ask (4,5) == none
#guard (single 7 edges 6 6).ask (2,4) == some 0
#guard algorithmWork 7 edges sources ≤ budget 7 7 4
#guard algorithmWork 7 edges [] == 0

end RestorableShortestPaths.BFS.Examples
