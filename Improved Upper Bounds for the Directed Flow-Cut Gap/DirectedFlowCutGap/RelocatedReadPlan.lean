import DirectedFlowCutGap.RelocatedReadList
import DirectedFlowCutGap.NaturalDispatchRefinement
import DirectedFlowCutGap.PhysicalCoverReader

/-! Read the whole rounding plan through the live heap addresses. The stored
binary words and decoded fractional rows are independent of those addresses. -/
namespace DirectedFlowCutGap.RelocatedReadPlan

open BinaryArithmetic FractionalCoverRawCore PhysicalCoverReader
open DispatchCore DispatchRelocation RelocatedReadList

private def fractionAt (heap : Array Cell) (fuel root : Nat) :
    Option BinaryRational.Fraction :=
  withPair heap root fun a b =>
    (readWord heap fuel a).bind fun num =>
    (readWord heap fuel b).bind fun den => (BinaryRational.fromBits num den).1

private def sizedRow (n : Nat) (words : List BinaryRational.Fraction) : Option (RawRow n) :=
  if h : words.length = n then
    some (BinaryFractionalRows.decodeRow ⟨words.toArray, by simpa using h⟩)
  else none

private def bestAt (n : Nat) (heap : Array Cell) (fuel root : Nat) : Option (RawRow n) :=
  withPair heap root fun _ next =>
    withPair heap next fun best _ =>
      (RelocatedReadList.readList heap (fractionAt heap fuel) fuel best).bind (sizedRow n)

private def ports (n : Nat) (first second : Bits) : Option (Fin n × Fin n) :=
  if h : value first < n ∧ value second < n then
    some (⟨value first,h.1⟩,⟨value second,h.2⟩)
  else none

private def zeroMask (n : Nat) (word : Bits) : Option (Plan n) :=
  if h : word.length = n then
    some (.zero ⟨word.toArray, by simpa using h⟩)
  else none

def read (n : Nat) (heap : Array Cell) (fuel root : Nat) : Option (Plan n) :=
  match heap[root]? with
  | some .nil => some .invalid
  | some (.pair tag body) =>
    match heap[tag]? with
    | some (.flag false) =>
      withPair heap body fun a b =>
        (readWord heap fuel a).bind fun first =>
        (readWord heap fuel b).bind fun second =>
          (ports n first second).bind fun d => some (.infeasible d)
    | some (.flag true) => (readWord heap fuel body).bind (zeroMask n)
    | some .nil => (RelocatedReadList.readList heap (bestAt n heap fuel) fuel body).map Plan.covers
    | _ => none
  | _ => none

private theorem fraction_matches {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (fuel : Nat) {addr : Nat} (inside : addr < small.heap.size) :
    fractionAt small.heap fuel addr = fractionAt large.heap fuel (f addr) := by
  unfold fractionAt
  apply withPair_matches h inside
  intro a ha b hb
  rw [readWord_matches h fuel ha, readWord_matches h fuel hb]

private theorem best_matches {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (n fuel : Nat) {addr : Nat} (inside : addr < small.heap.size) :
    bestAt n small.heap fuel addr = bestAt n large.heap fuel (f addr) := by
  unfold bestAt
  apply withPair_matches h inside
  intro _ _ next ready
  apply withPair_matches h ready
  intro best found _ _
  rw [readList_matches h (fun _ atCell => fraction_matches h fuel atCell) fuel found]

theorem read_matches {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (n fuel : Nat) {root : Nat} (within : root < small.heap.size) :
    read n small.heap fuel root = read n large.heap fuel (f root) := by
  have rootRead : small.heap[root]? = some small.heap[root] := Array.getElem?_eq_getElem within
  have matched := h.cell rootRead
  simp only [read, rootRead, matched]
  cases rootSaved : small.heap[root] with
  | nil | flag => rfl
  | pair tag body =>
    have fields := h.cellRange rootRead
    rw [rootSaved] at fields
    let tagCell : Cell := small.heap[tag]'(fields.1)
    have tagRead : small.heap[tag]? = some tagCell :=
      Array.getElem?_eq_getElem fields.1
    have tagMatched := h.cell tagRead
    simp only [mapCell, tagRead, tagMatched]
    cases tagSaved : tagCell with
    | pair => rfl
    | nil => rw [readList_matches h (fun _ found => best_matches h n fuel found) fuel fields.2]
    | flag bit =>
      cases bit
      · apply withPair_matches h fields.2
        intro a ha b hb
        rw [readWord_matches h fuel ha, readWord_matches h fuel hb]
      · rw [readWord_matches h fuel fields.2]

private theorem bind_mono {A B : Type} {x y : Option A} {p q : A → Option B} {out : B}
    (value : ∀ a, x = some a → y = some a)
    (finish : ∀ a, p a = some out → q a = some out)
    (known : x.bind p = some out) : y.bind q = some out := by
  cases chosen : x with
  | none => simp only [chosen, Option.bind_none, reduceCtorEq] at known
  | some a =>
    rw [chosen, Option.bind_some] at known
    rw [value a chosen, Option.bind_some]
    exact finish a known

private theorem map_mono {A B : Type} {x y : Option A} (f : A → B) {out : B}
    (value : ∀ a, x = some a → y = some a)
    (known : x.map f = some out) : y.map f = some out := by
  cases chosen : x with
  | none => simp only [chosen, Option.map_none, reduceCtorEq] at known
  | some a =>
    rw [value a chosen]
    simpa only [chosen] using known

private theorem word_mono {heap : Array Cell} {root fuel wide : Nat} {bs : Bits}
    (grows : fuel ≤ wide)
    (found : RelocatedReadList.readWord heap fuel root = some bs) :
    RelocatedReadList.readWord heap wide root = some bs :=
  readList_success_mono (fun _ _ answer => answer) grows found

private theorem fraction_mono {heap : Array Cell} {root fuel wide : Nat}
    {out : BinaryRational.Fraction} (grows : fuel ≤ wide)
    (found : fractionAt heap fuel root = some out) :
    fractionAt heap wide root = some out := by
  unfold fractionAt at found ⊢
  apply withPair_success _ found
  intro a b fraction
  apply bind_mono (fun _ word => word_mono grows word) _ fraction
  intro num rest
  exact bind_mono (fun _ word => word_mono grows word) (fun _ eq => eq) rest

private theorem best_mono {heap : Array Cell} {n root fuel wide : Nat} {out : RawRow n}
    (grows : fuel ≤ wide) (found : bestAt n heap fuel root = some out) :
    bestAt n heap wide root = some out := by
  unfold bestAt at found ⊢
  apply withPair_success _ found
  intro _ next row
  apply withPair_success _ row
  intro best _ fractions
  exact bind_mono
    (fun _ earlier => readList_success_mono (fun _ _ ok => fraction_mono grows ok) grows earlier)
    (fun _ eq => eq) fractions

theorem read_mono {heap : Array Cell} {n root fuel wide : Nat} {out : Plan n}
    (grows : fuel ≤ wide) (found : read n heap fuel root = some out) :
    read n heap wide root = some out := by
  cases start : heap[root]? with
  | none => simp only [read, start, reduceCtorEq] at found
  | some rootCell =>
    cases rootCell with
    | nil => simpa only [read, start] using found
    | flag => simp only [read, start, reduceCtorEq] at found
    | pair tag body =>
      cases code : heap[tag]? with
      | none => simp only [read, start, code, reduceCtorEq] at found
      | some tagCell =>
        cases tagCell with
        | pair => simp only [read, start, code, reduceCtorEq] at found
        | nil =>
          simp only [read, start, code] at found ⊢
          exact map_mono Plan.covers (fun _ rows =>
            readList_success_mono (fun _ _ ok => best_mono grows ok) grows rows) found
        | flag bit =>
          cases bit
          · simp only [read, start, code] at found ⊢
            apply withPair_success _ found
            intro left right resolved
            apply bind_mono (fun _ word => word_mono grows word) _ resolved
            intro first resolved
            exact bind_mono (fun _ word => word_mono grows word) (fun _ eq => eq) resolved
          · simp only [read, start, code] at found ⊢
            exact bind_mono (fun _ word => word_mono grows word) (fun _ eq => eq) found

open NaturalDispatchRefinement (observation)

private def observedCell : Cell → ImmutableReferenceSimulation.Cell Nat
  | .nil => .nil
  | .flag bit => .flag bit
  | .pair a b => .pair a b

private theorem cell_view {slots : Nat} (s : State slots) (addr : Nat) :
    (observation s).heap[addr]? = (s.heap[addr]?).map observedCell := by
  simp only [observation, List.getElem?_map, Array.getElem?_toList]
  rfl

private theorem size_view {slots : Nat} (s : State slots) :
    (observation s).heap.length = s.heap.size := by
  simp only [observation, List.length_map, Array.length_toList]

private theorem list_view {slots : Nat} {A : Type} (s : State slots)
    {onArray onList : Nat → Option A} (reads : ∀ i, onArray i = onList i)
    (fuel root : Nat) :
    RelocatedReadList.readList s.heap onArray fuel root =
      PhysicalCoverReader.readList (observation s).heap onList fuel root := by
  induction fuel generalizing root with
  | zero => rfl
  | succ fuel ih =>
    simp only [RelocatedReadList.readList, PhysicalCoverReader.readList, cell_view]
    cases found : s.heap[root]? with
    | none => rfl
    | some item =>
      cases item with
      | nil | flag => rfl
      | pair head tail =>
        simp only [Option.map_some, observedCell, reads head, ih tail]
        cases onList head <;>
          cases PhysicalCoverReader.readList (observation s).heap onList fuel tail <;> rfl

private theorem word_view {slots : Nat} (s : State slots) (root : Nat) :
    RelocatedReadList.readWord s.heap s.heap.size root =
      PhysicalCoverReader.readWord (observation s).heap root := by
  unfold RelocatedReadList.readWord PhysicalCoverReader.readWord
  rw [size_view]
  apply list_view
  intro i
  change readFlag s.heap i =
    (match (observation s).heap[i]? with | some (.flag bit) => some bit | _ => none)
  rw [cell_view]
  unfold readFlag
  cases s.heap[i]? with
  | none => rfl
  | some item => cases item <;> rfl

private theorem fraction_view {slots : Nat} (s : State slots) (root : Nat) :
    fractionAt s.heap s.heap.size root =
      PhysicalCoverReader.readFraction (observation s).heap root := by
  simp only [fractionAt, withPair, PhysicalCoverReader.readFraction, cell_view]
  cases s.heap[root]? with
  | none => rfl
  | some item =>
    cases item with
    | nil | flag => rfl
    | pair a b =>
      simp only [Option.map_some, observedCell, word_view]
      rfl

private theorem best_view {slots : Nat} (s : State slots) (n root : Nat) :
    bestAt n s.heap s.heap.size root =
      PhysicalCoverReader.readBest n (observation s).heap root := by
  simp only [bestAt, withPair, PhysicalCoverReader.readBest, cell_view]
  cases s.heap[root]? with
  | none => rfl
  | some item =>
    cases item with
    | nil | flag => rfl
    | pair _ next =>
      simp only [Option.map_some, observedCell, size_view]
      change (withPair s.heap next fun best _ =>
        (RelocatedReadList.readList s.heap (fractionAt s.heap s.heap.size) s.heap.size best).bind
          (sizedRow n)) =
        ((s.heap[next]?).map observedCell).bind (fun
          | .pair best _ =>
            (PhysicalCoverReader.readList (observation s).heap
              (PhysicalCoverReader.readFraction (observation s).heap) s.heap.size best).bind (sizedRow n)
          | _ => none)
      unfold withPair
      cases s.heap[next]? with
      | none => rfl
      | some item =>
        cases item with
        | nil | flag => rfl
        | pair best _ =>
          simp only [Option.map_some, observedCell, Option.bind_some, list_view s (fraction_view s)]

theorem reference_read {slots : Nat} (s : State slots) (n root : Nat) :
    read n s.heap s.heap.size root =
      PhysicalCoverReader.readPlan n (observation s).heap root := by
  simp only [read, PhysicalCoverReader.readPlan, cell_view]
  cases s.heap[root]? with
  | none => rfl
  | some item =>
    cases item with
    | nil | flag => rfl
    | pair tag body =>
      simp only [Option.map_some, observedCell, size_view]
      cases s.heap[tag]? with
      | none => rfl
      | some item =>
        cases item with
        | pair => rfl
        | nil =>
          simp only [Option.map_some, observedCell, list_view s (best_view s n)]
        | flag bit =>
          cases bit
          · simp only [Option.map_some, observedCell, withPair]
            cases s.heap[body]? with
            | none => rfl
            | some item =>
              cases item with
              | nil | flag => rfl
              | pair a b =>
                simp only [Option.map_some, observedCell, word_view]
                rfl
          · simp only [Option.map_some, observedCell, word_view]
            rfl

end DirectedFlowCutGap.RelocatedReadPlan
