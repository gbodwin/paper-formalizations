import RestorableShortestPaths.CoreFrameApply

/-!
# Stream-level conclusions for Theorem 8 and Corollary 9

This instantiates the receiver interface on exactly the packets and
silences in FrameBlocks, using the public dimensions of each stage.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

open Local Discovery

variable {n m c D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

def block₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₂ n m c :=
  fun {_} j S z => received₂ P edge j S z

def block₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₃ n m c :=
  fun {_} j S z => received₃ P edge j S z

theorem block₂_correct (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (c : Nat) : Correct₂ G P edge (block₂ P edge c) :=
  fun h => received₂_match h

theorem block₃_correct (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (c : Nat) : Correct₃ G P edge (block₃ P edge c) :=
  fun h => received₃_match h

theorem theorem8_streams (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Preserved₂ G P edge D S (block₂ P edge c) ∧ Preserved₃ G P edge D S (block₃ P edge c) :=
  ⟨Correct₂.preserve (block₂_correct G P edge c) h hp hn hc hd hs,
    Correct₃.preserve (block₃_correct G P edge c) h hp hn hc hd hs⟩

theorem corollary9_streams (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Spanned₂ G P edge D c (block₂ P edge (c+2)) ∧ Spanned₃ G P edge D c (block₃ P edge (c+2)) :=
  ⟨Correct₂.span (block₂_correct G P edge (c+2)) h hp hn hd,Correct₃.span (block₃_correct G P edge (c+2)) h hp hn hd⟩

end RestorableShortestPaths.Distributed.Truncated.Blocks
