import DirectedFlowCutGap.DispatchRelocation

/-! Read the same serialized lists before and after changing live addresses.
The two readers use a common traversal limit. -/
namespace DirectedFlowCutGap.RelocatedReadList

open DispatchCore DispatchRelocation

def readList {A : Type} (heap : Array Cell) (read : Nat → Option A) :
    Nat → Nat → Option (List A)
  | 0, _ => none
  | fuel+1, root =>
    match heap[root]? with
    | some .nil => some []
    | some (.pair head tail) =>
      match read head with
      | none => none
      | some value => (readList heap read fuel tail).map (List.cons value)
    | _ => none

theorem readList_matches {slots : Nat} {A : Type} {f : Nat → Nat}
    {small large : State slots} (h : Renames f small large)
    {readSmall readLarge : Nat → Option A}
    (reader : ∀ addr < small.heap.size, readSmall addr = readLarge (f addr))
    (fuel : Nat) {root : Nat} (inside : root < small.heap.size) :
    readList small.heap readSmall fuel root = readList large.heap readLarge fuel (f root) := by
  induction fuel generalizing root with
  | zero => rfl
  | succ fuel ih =>
    have read : small.heap[root]? = some small.heap[root] := Array.getElem?_eq_getElem inside
    have same := h.cell read
    simp only [readList, read, same]
    cases saved : small.heap[root] with
    | nil | flag => rfl
    | pair left right =>
      have valid := h.cellRange read
      rw [saved] at valid
      simp only [mapCell, reader left valid.1, ih valid.2]

def readFlag (heap : Array Cell) (root : Nat) : Option Bool :=
  match heap[root]? with
  | some (.flag bit) => some bit
  | _ => none

def readWord (heap : Array Cell) (fuel root : Nat) : Option (List Bool) :=
  readList heap (readFlag heap) fuel root

theorem readFlag_matches {slots : Nat} {f : Nat → Nat}
    {small large : State slots} (h : Renames f small large) {root : Nat}
    (inside : root < small.heap.size) :
    readFlag small.heap root = readFlag large.heap (f root) := by
  have read : small.heap[root]? = some small.heap[root] := Array.getElem?_eq_getElem inside
  have same := h.cell read
  simp only [readFlag, read, same]
  cases small.heap[root] <;> rfl

theorem readWord_matches {slots : Nat} {f : Nat → Nat}
    {small large : State slots} (h : Renames f small large) (fuel : Nat) {root : Nat}
    (inside : root < small.heap.size) :
    readWord small.heap fuel root = readWord large.heap fuel (f root) :=
  readList_matches h (fun _ found => readFlag_matches h found) fuel inside

theorem readList_success_mono {A : Type} {heap : Array Cell}
    {smaller larger : Nat → Option A} {fuel expanded root : Nat} {items : List A}
    (reader : ∀ index value, smaller index = some value → larger index = some value)
    (width : fuel ≤ expanded) (source : readList heap smaller fuel root = some items) :
    readList heap larger expanded root = some items := by
  induction fuel generalizing expanded root items with
  | zero => contradiction
  | succ fuel ih =>
    cases expanded with
    | zero => omega
    | succ expanded =>
      cases cell : heap[root]? with
      | none => simp only [readList, cell, reduceCtorEq] at source
      | some value =>
        cases value with
        | nil =>
          simp only [readList, cell] at source ⊢
          exact source
        | flag => simp only [readList, cell, reduceCtorEq] at source
        | pair head tail =>
          cases candidate : smaller head with
          | none => simp only [readList, cell, candidate, reduceCtorEq] at source
          | some headValue =>
            cases rest : readList heap smaller fuel tail with
            | none =>
              simp only [readList, cell, candidate, rest, Option.map_none, reduceCtorEq] at source
            | some tailValues =>
              have other := reader head headValue candidate
              have next := ih (Nat.succ_le_succ_iff.mp width) rest
              simpa only [readList, cell, other, next, Option.map_some] using
                (show some (headValue :: tailValues) = some items from by
                  simpa only [readList, cell, candidate, rest, Option.map_some] using source)

def withPair {A : Type} (heap : Array Cell) (root : Nat)
    (use : Nat → Nat → Option A) : Option A :=
  match heap[root]? with
  | some (.pair left right) => use left right
  | _ => none

theorem withPair_matches {slots : Nat} {A : Type} {f : Nat → Nat}
    {small large : State slots} (h : Renames f small large)
    {root : Nat} (inside : root < small.heap.size) {readSmall readLarge : Nat → Nat → Option A}
    (ordered : ∀ a < small.heap.size, ∀ b < small.heap.size,
      readSmall a b = readLarge (f a) (f b)) :
    withPair small.heap root readSmall = withPair large.heap (f root) readLarge := by
  have read : small.heap[root]? = some small.heap[root] := Array.getElem?_eq_getElem inside
  have same := h.cell read
  simp only [withPair, read, same]
  cases saved : small.heap[root] with
  | nil | flag => rfl
  | pair left right =>
    have valid := h.cellRange read
    rw [saved] at valid
    exact ordered left valid.1 right valid.2

theorem withPair_success {A : Type} {heap : Array Cell} {root : Nat}
    {first later : Nat → Nat → Option A} {v : A}
    (refines : ∀ a b, first a b = some v → later a b = some v)
    (found : withPair heap root first = some v) :
    withPair heap root later = some v := by
  cases cell : heap[root]? with
  | none => simp only [withPair, cell, reduceCtorEq] at found
  | some value =>
    cases value with
    | nil | flag => simp only [withPair, cell, reduceCtorEq] at found
    | pair a b =>
      simp only [withPair, cell] at found ⊢
      exact refines a b found

end DirectedFlowCutGap.RelocatedReadList
