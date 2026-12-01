import DirectedFlowCutGap.CachedHeapRecords
import DirectedFlowCutGap.RelocatedRecordRead
import DirectedFlowCutGap.MeasuredBinaryValue
import DirectedFlowCutGap.RelocatedListWork
import DirectedFlowCutGap.PhysicalCoverAccess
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

open DirectedFlowCutGap.PhysicalCoverAccess (Read)

private def measuredPair {A : Type} (heap : Array Cell) (root : Nat) (use : Nat → Nat → Read A) :
    Read A :=
  match heap[root]? with
  | some (.pair a b) =>
    let answer := use a b
    (answer.1,answer.2+1)
  | _ => (none,1)

private theorem measuredPair_value {A : Type} (heap : Array Cell) (root : Nat) (use : Nat → Nat → Read A) :
    (measuredPair heap root use).1 = withPair heap root (fun a b => (use a b).1) := by
  unfold measuredPair withPair
  cases heap[root]? with
  | none => rfl
  | some cell => cases cell <;> rfl

private theorem measuredPair_work {A : Type} (heap : Array Cell) (root : Nat) (use : Nat → Nat → Read A)
    {bound : Nat} (paid : ∀ a b, (use a b).2 ≤ bound) :
    (measuredPair heap root use).2 ≤ bound+1 := by
  unfold measuredPair
  cases heap[root]? with
  | none => exact Nat.le_add_left 1 _
  | some cell =>
    cases cell with
    | nil | flag => exact Nat.le_add_left 1 _
    | pair a b => exact Nat.succ_le_succ (paid a b)

private def measuredFraction (heap : Array Cell) (fuel root : Nat) : Read BinaryRational.Fraction :=
  measuredPair heap root fun a b => do
    let num ← RelocatedListWork.word heap fuel a
    let den ← RelocatedListWork.word heap fuel b
    BinaryRational.fromBits num den

private theorem measuredFraction_value (heap : Array Cell) (fuel root : Nat) :
    (measuredFraction heap fuel root).1 = fractionAt heap fuel root := by
  simp only [measuredFraction, fractionAt, measuredPair_value, Read.bind_value, RelocatedListWork.word_value]

private theorem measuredFraction_work (heap : Array Cell) (fuel root : Nat) :
    (measuredFraction heap fuel root).2 ≤ 18*fuel+15 := by
  have bounded : (measuredFraction heap fuel root).2 ≤ ((3*fuel+1)+((3*fuel+1)+12*(fuel+1)))+1 := by
    unfold measuredFraction
    apply measuredPair_work
    intro a b
    apply Read.bind_bound (RelocatedListWork.word_work heap fuel a)
    intro num _
    apply Read.bind_bound (RelocatedListWork.word_work heap fuel b)
    intro den denFound
    exact (BinaryRational.fromBits_charge num den).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (RelocatedListWork.word_length denFound) 1))
  omega

private theorem fraction_width {heap : Array Cell} {fuel root : Nat} {fraction : BinaryRational.Fraction}
    (found : (measuredFraction heap fuel root).1 = some fraction) :
    fraction.num.length ≤ fuel ∧ fraction.den.length ≤ fuel := by
  rw [measuredFraction_value] at found
  unfold fractionAt withPair at found
  cases reached : heap[root]? with
  | none => simp only [reached, reduceCtorEq] at found
  | some cell =>
    cases cell with
    | nil | flag => simp only [reached, reduceCtorEq] at found
    | pair a b =>
      simp only [reached] at found
      obtain ⟨num,actual,body⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨den,saved,returned⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨numEq,denEq⟩ := BinaryRational.fromBits_fields num den returned
      rw [numEq,denEq]
      exact ⟨RelocatedListWork.readList_length actual,RelocatedListWork.readList_length saved⟩

private abbrev valueMeasured := MeasuredBinaryValue.read

private theorem valueMeasured_value (word : Bits) : (valueMeasured word).1 = value word :=
  MeasuredBinaryValue.read_value word

private def valueWork {R : Type*} [Semiring R] (fuel : R) : R := MeasuredBinaryValue.budget fuel

private theorem valueMeasured_work_le {word : Bits} {fuel : Nat} (fits : word.length ≤ fuel) :
    (valueMeasured word).2 ≤ valueWork fuel :=
  (MeasuredBinaryValue.read_work word).trans (MeasuredBinaryValue.budget_mono fits)

private def measuredPorts (n : Nat) (first second : Bits) : Read (Fin n × Fin n) :=
  let a := valueMeasured first
  let b := valueMeasured second
  let answer := if h : a.1 < n ∧ b.1 < n then some (⟨a.1,h.1⟩,⟨b.1,h.2⟩) else none
  (answer,a.2+b.2+2*(n+first.length+second.length+1))

private theorem measuredPorts_value (n : Nat) (first second : Bits) :
    (measuredPorts n first second).1 = ports n first second := by
  simp only [measuredPorts, ports, valueMeasured_value]

private def portsWork {R : Type*} [Semiring R] (n fuel : R) : R := 2*valueWork fuel+2*(n+2*fuel+1)

private theorem measuredPorts_work (n : Nat) {first second : Bits} {fuel : Nat}
    (a : first.length ≤ fuel) (b : second.length ≤ fuel) :
    (measuredPorts n first second).2 ≤ portsWork n fuel := by
  have aWork := valueMeasured_work_le a
  have bWork := valueMeasured_work_le b
  change (valueMeasured first).2+(valueMeasured second).2+2*(n+first.length+second.length+1) ≤
    2*valueWork fuel+2*(n+2*fuel+1)
  omega

private def rowFieldWork (q : BinaryRational.Fraction) : Nat :=
  (valueMeasured q.num).2+(valueMeasured q.den).2+2

private def rowFieldsWork : List BinaryRational.Fraction → Nat
  | [] => 0
  | q::rest => rowFieldWork q + rowFieldsWork rest

private theorem rowFieldsWork_bound (words : List BinaryRational.Fraction) {fuel : Nat}
    (width : ∀ q ∈ words, q.num.length ≤ fuel ∧ q.den.length ≤ fuel) :
    rowFieldsWork words ≤ words.length*(2*valueWork fuel+2) := by
  induction words with
  | nil => simp only [rowFieldsWork, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons q rest ih =>
    obtain ⟨num,den⟩ := width q List.mem_cons_self
    have here : rowFieldWork q ≤ 2*valueWork fuel+2 := by
      have numCost := valueMeasured_work_le num
      have denCost := valueMeasured_work_le den
      unfold rowFieldWork
      omega
    have remaining := ih (fun b atRest => width b (List.mem_cons_of_mem _ atRest))
    change rowFieldWork q+rowFieldsWork rest ≤ (rest.length+1)*(2*valueWork fuel+2)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def measuredRow (n : Nat) (words : List BinaryRational.Fraction) : Read (RawRow n) :=
  (sizedRow n words,words.length+1+
    if words.length=n then 2*words.length+rowFieldsWork words else 0)

private def rowWork {R : Type*} [Semiring R] (fuel : R) : R := fuel*(2*valueWork fuel+5)+1

private theorem measuredRow_work (n : Nat) {words : List BinaryRational.Fraction} {fuel : Nat}
    (count : words.length ≤ fuel) (width : ∀ q ∈ words, q.num.length ≤ fuel ∧ q.den.length ≤ fuel) :
    (measuredRow n words).2 ≤ rowWork fuel := by
  have fields := rowFieldsWork_bound words width
  have growing := Nat.mul_le_mul_right (2*valueWork fuel+5) count
  have sum : words.length*(2*valueWork fuel+5) =
      words.length*(2*valueWork fuel+2)+3*words.length := by
    rw [show 2*valueWork fuel+5 = (2*valueWork fuel+2)+3 by omega, Nat.mul_add, Nat.mul_comm 3]
  unfold measuredRow rowWork
  dsimp only
  split <;> omega

private def measuredBest (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (RawRow n) :=
  measuredPair heap root fun _ next =>
    measuredPair heap next fun best _ =>
      RelocatedListWork.readCounted heap (measuredFraction heap fuel) fuel best >>= measuredRow n

private theorem measuredBest_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredBest n heap fuel root).1 = bestAt n heap fuel root := by
  simp only [measuredBest, bestAt, measuredPair_value, Read.bind_value, RelocatedListWork.readCounted_value,
    measuredFraction_value, measuredRow]

private def bestWork {R : Type*} [Semiring R] (fuel : R) : R := fuel*(18*fuel+17)+1+rowWork fuel+2

private theorem measuredBest_work (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredBest n heap fuel root).2 ≤ bestWork fuel := by
  have bound : (measuredBest n heap fuel root).2 ≤ (fuel*(18*fuel+15+2)+1+rowWork fuel)+1+1 := by
    unfold measuredBest
    apply measuredPair_work
    intro _ next
    apply measuredPair_work
    intro best _
    apply Read.bind_bound (RelocatedListWork.readCounted_work heap (measuredFraction heap fuel)
      (measuredFraction_work heap fuel) fuel best)
    intro words found
    rw [RelocatedListWork.readCounted_value] at found
    exact measuredRow_work n (RelocatedListWork.readList_length found)
      (RelocatedListWork.readList_forall (fun _ _ item => fraction_width item) found)
  simpa [bestWork, Nat.add_assoc] using bound

private def measuredInfeasible (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  measuredPair heap root fun a b => do
    let first ← RelocatedListWork.word heap fuel a
    let second ← RelocatedListWork.word heap fuel b
    let demand ← measuredPorts n first second
    pure (.infeasible demand)

private theorem measuredInfeasible_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredInfeasible n heap fuel root).1 =
      withPair heap root (fun a b => (readWord heap fuel a).bind fun first =>
        (readWord heap fuel b).bind fun second => (ports n first second).bind fun d => some (.infeasible d)) := by
  simp only [measuredInfeasible, measuredPair_value, Read.bind_value, RelocatedListWork.word_value,
    measuredPorts_value, Read.pure_value]

private def infeasibleWork {R : Type*} [Semiring R] (n fuel : R) : R :=
  (3*fuel+1)+((3*fuel+1)+portsWork n fuel)+1

private theorem measuredInfeasible_work (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredInfeasible n heap fuel root).2 ≤ infeasibleWork n fuel := by
  unfold measuredInfeasible infeasibleWork
  apply measuredPair_work
  intro a b
  apply Read.bind_bound (RelocatedListWork.word_work heap fuel a)
  intro first firstFound
  apply Read.bind_bound (RelocatedListWork.word_work heap fuel b)
  intro second secondFound
  exact Read.bind_bound (first := portsWork n fuel) (later := 0)
    (measuredPorts_work n (RelocatedListWork.word_length firstFound)
    (RelocatedListWork.word_length secondFound)) (fun _ _ => Nat.le_refl 0)

private def measuredZero (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) := do
  let raw ← RelocatedListWork.word heap fuel root
  (zeroMask n raw,2*raw.length+1)

private theorem measuredZero_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredZero n heap fuel root).1 = (readWord heap fuel root).bind (zeroMask n) := by
  simp only [measuredZero, Read.bind_value, RelocatedListWork.word_value]

private def zeroWork {R : Type*} [Semiring R] (fuel : R) : R := (3*fuel+1)+(2*fuel+1)

private theorem measuredZero_work (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredZero n heap fuel root).2 ≤ zeroWork fuel := by
  unfold measuredZero zeroWork
  apply Read.bind_bound (RelocatedListWork.word_work heap fuel root)
  intro raw found
  have bits := RelocatedListWork.word_length found
  change 2*raw.length+1 ≤ 2*fuel+1
  omega

private def measuredCovers (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  let found := RelocatedListWork.readCounted heap (measuredBest n heap fuel) fuel root
  (found.1.map Plan.covers,found.2)

private theorem measuredCovers_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredCovers n heap fuel root).1 =
      (RelocatedReadList.readList heap (bestAt n heap fuel) fuel root).map Plan.covers := by
  simp only [measuredCovers, RelocatedListWork.readCounted_value, measuredBest_value]

private def coversWork {R : Type*} [Semiring R] (fuel : R) : R := fuel*(bestWork fuel+2)+1

private theorem measuredCovers_work (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (measuredCovers n heap fuel root).2 ≤ coversWork fuel :=
  RelocatedListWork.readCounted_work heap (measuredBest n heap fuel)
    (measuredBest_work n heap fuel) fuel root

private def measuredBody (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  match heap[root]? with
  | some .nil => pure .invalid
  | some (.pair tag body) =>
    match heap[tag]? with
    | some (.flag false) => measuredInfeasible n heap fuel body
    | some (.flag true) => measuredZero n heap fuel body
    | some .nil => measuredCovers n heap fuel body
    | _ => Read.failure
  | _ => Read.failure

def readMeasured (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  let body := measuredBody n heap fuel root
  (body.1,body.2+2)

theorem readMeasured_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (readMeasured n heap fuel root).1 = read n heap fuel root := by
  change (measuredBody n heap fuel root).1 = _
  cases reached : heap[root]? with
  | none => simp only [measuredBody, read, reached, Read.failure_value]
  | some entry =>
    cases entry with
    | nil => simp only [measuredBody, read, reached, Read.pure_value]
    | flag => simp only [measuredBody, read, reached, Read.failure_value]
    | pair tag body =>
      cases tagged : heap[tag]? with
      | none => simp only [measuredBody, read, reached, tagged, Read.failure_value]
      | some label =>
        cases label with
        | nil => simp only [measuredBody, read, reached, tagged, measuredCovers_value]
        | pair => simp only [measuredBody, read, reached, tagged, Read.failure_value]
        | flag mode =>
          cases mode with
          | false => simp only [measuredBody, read, reached, tagged, measuredInfeasible_value]
          | true => simp only [measuredBody, read, reached, tagged, measuredZero_value]

def readWork {R : Type*} [Semiring R] (n fuel : R) : R :=
  infeasibleWork n fuel+zeroWork fuel+coversWork fuel+2

/-- Charge all conducted record scans, bit-field conversion and result assembly.
Array lookup and result-cell writes are units in this account. -/
theorem readMeasured_work (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (readMeasured n heap fuel root).2 ≤ readWork n fuel := by
  have body : (measuredBody n heap fuel root).2 ≤ infeasibleWork n fuel+zeroWork fuel+coversWork fuel := by
    cases reached : heap[root]? with
    | none => simp only [measuredBody, reached, Read.failure_charge, Nat.zero_le]
    | some entry =>
      cases entry with
      | nil => simp only [measuredBody, reached, Read.pure_charge, Nat.zero_le]
      | flag => simp only [measuredBody, reached, Read.failure_charge, Nat.zero_le]
      | pair tag data =>
        cases tagged : heap[tag]? with
        | none => simp only [measuredBody, reached, tagged, Read.failure_charge, Nat.zero_le]
        | some label =>
          cases label with
          | nil =>
            simp only [measuredBody, reached, tagged]
            have paid := measuredCovers_work n heap fuel data
            omega
          | pair => simp only [measuredBody, reached, tagged, Read.failure_charge, Nat.zero_le]
          | flag mode =>
            cases mode with
            | false =>
              simp only [measuredBody, reached, tagged]
              have paid := measuredInfeasible_work n heap fuel data
              omega
            | true =>
              simp only [measuredBody, reached, tagged]
              have paid := measuredZero_work n heap fuel data
              omega
  exact Nat.add_le_add_right body 2

theorem readWork_mono {n m fuel larger : Nat} (dimensions : n ≤ m) (steps : fuel ≤ larger) :
    readWork n fuel ≤ readWork m larger := by
  unfold readWork infeasibleWork zeroWork coversWork portsWork bestWork rowWork valueWork MeasuredBinaryValue.budget
  gcongr

theorem readWork_eval (n fuel : Polynomial Nat) (atSize : Nat) :
    (readWork n fuel).eval atSize = readWork (n.eval atSize) (fuel.eval atSize) := by
  simp [readWork, infeasibleWork, zeroWork, coversWork, portsWork, bestWork, rowWork, valueWork, MeasuredBinaryValue.budget]

/-! Terminal plan lookup with the same charged reads as the copied dispatcher. -/

private def copiedPair {A : Type} (heap : Array Cell) (root : Nat)
    (use : Nat → Nat → Read A) : Read A :=
  let target := RelocatedRecordRead.cell heap root
  let answer := match target.1 with
    | some (.pair a b) => use a b
    | _ => Read.failure
  (answer.1,target.2+answer.2+1)

private theorem copiedPair_value {A : Type} (heap : Array Cell) (root : Nat)
    (use : Nat → Nat → Read A) :
    (copiedPair heap root use).1 = withPair heap root (fun a b => (use a b).1) := by
  simp only [copiedPair,RelocatedRecordRead.cell_value,withPair]
  cases heap[root]? with
  | none => rfl
  | some cell => cases cell <;> rfl

private def pairFee {R : Type*} [Semiring R] (space : R) : R :=
  RelocatedRecordRead.recordBudget space space+1

private theorem copiedPair_work {A : Type} {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (rootFit : root ≤ space)
    (use : Nat → Nat → Read A) {bound : Nat}
    (paid : ∀ a b, a ≤ space → b ≤ space → (use a b).2 ≤ bound) :
    (copiedPair heap root use).2 ≤ bound+pairFee space := by
  have scanned := RelocatedRecordRead.cell_work fits rootFit
  cases loaded : heap[root]? with
  | none =>
    simp only [copiedPair,RelocatedRecordRead.cell_value,loaded,Read.failure_charge,pairFee]
    omega
  | some cell =>
    cases cell with
    | nil | flag =>
      simp only [copiedPair,RelocatedRecordRead.cell_value,loaded,Read.failure_charge,pairFee]
      omega
    | pair a b =>
      obtain ⟨left,right⟩ := fits.fields loaded
      have nested := paid a b (Nat.le_of_lt_succ left) (Nat.le_of_lt_succ right)
      simp only [copiedPair,RelocatedRecordRead.cell_value,loaded,pairFee]
      omega

private def copiedFraction (heap : Array Cell) (fuel root : Nat) : Read BinaryRational.Fraction :=
  copiedPair heap root fun a b => do
    let num ← RelocatedRecordRead.word heap fuel a
    let den ← RelocatedRecordRead.word heap fuel b
    BinaryRational.fromBits num den

private theorem copiedFraction_value (heap : Array Cell) (fuel root : Nat) :
    (copiedFraction heap fuel root).1 = fractionAt heap fuel root := by
  simp only [copiedFraction,fractionAt,copiedPair_value,Read.bind_value,RelocatedRecordRead.word_value]

private def copiedFractionWork {R : Type*} [Semiring R] (space fuel : R) : R :=
  (RelocatedRecordRead.wordWork space fuel+
    (RelocatedRecordRead.wordWork space fuel+12*(fuel+1)))+pairFee space

private theorem copiedFraction_work {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (copiedFraction heap fuel root).2 ≤ copiedFractionWork space fuel := by
  unfold copiedFraction copiedFractionWork
  apply copiedPair_work fits address
  intro a b left right
  apply Read.bind_bound (RelocatedRecordRead.word_work fits fuel left)
  intro num _
  apply Read.bind_bound (RelocatedRecordRead.word_work fits fuel right)
  intro den observed
  exact (BinaryRational.fromBits_charge num den).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (RelocatedRecordRead.word_length observed) 1))

private theorem copiedFraction_width {heap : Array Cell} {fuel root : Nat} {q : BinaryRational.Fraction}
    (found : (copiedFraction heap fuel root).1 = some q) : q.num.length ≤ fuel ∧ q.den.length ≤ fuel := by
  apply fraction_width (heap := heap) (root := root)
  rw [measuredFraction_value]
  rwa [copiedFraction_value] at found

private def copiedBest (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (RawRow n) :=
  copiedPair heap root fun _ next =>
    copiedPair heap next fun best _ =>
      RelocatedRecordRead.list heap (copiedFraction heap fuel) fuel best >>= measuredRow n

private theorem copiedBest_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (copiedBest n heap fuel root).1 = bestAt n heap fuel root := by
  simp only [copiedBest,bestAt,copiedPair_value,Read.bind_value,RelocatedRecordRead.list_value,
    copiedFraction_value,measuredRow]

private def copiedBestWork {R : Type*} [Semiring R] (space fuel : R) : R :=
  RelocatedRecordRead.listWork space (copiedFractionWork space fuel) fuel+rowWork fuel+
    pairFee space+pairFee space

private theorem copiedBest_work (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (copiedBest n heap fuel root).2 ≤ copiedBestWork space fuel := by
  unfold copiedBest copiedBestWork
  apply copiedPair_work fits address
  intro _ next _ tail
  apply copiedPair_work fits tail
  intro best _ bestFit _
  apply Read.bind_bound (RelocatedRecordRead.list_work fits (copiedFraction heap fuel)
    (fun _ bound => copiedFraction_work fits fuel bound) fuel bestFit)
  intro words found
  rw [RelocatedRecordRead.list_value] at found
  exact measuredRow_work n (RelocatedListWork.readList_length found)
    (RelocatedListWork.readList_forall (fun _ _ entry => copiedFraction_width entry) found)

private def copiedInfeasible (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  copiedPair heap root fun a b => do
    let first ← RelocatedRecordRead.word heap fuel a
    let second ← RelocatedRecordRead.word heap fuel b
    let demand ← measuredPorts n first second
    pure (.infeasible demand)

private theorem copiedInfeasible_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (copiedInfeasible n heap fuel root).1 =
      withPair heap root (fun a b => (readWord heap fuel a).bind fun first =>
        (readWord heap fuel b).bind fun second => (ports n first second).bind fun d => some (.infeasible d)) := by
  simp only [copiedInfeasible,copiedPair_value,Read.bind_value,RelocatedRecordRead.word_value,
    measuredPorts_value,Read.pure_value]

private def copiedInfeasibleWork {R : Type*} [Semiring R] (n space fuel : R) : R :=
  (RelocatedRecordRead.wordWork space fuel+(RelocatedRecordRead.wordWork space fuel+portsWork n fuel))+
    pairFee space

private theorem copiedInfeasible_work (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (copiedInfeasible n heap fuel root).2 ≤ copiedInfeasibleWork n space fuel := by
  unfold copiedInfeasible copiedInfeasibleWork
  apply copiedPair_work fits address
  intro a b left right
  apply Read.bind_bound (RelocatedRecordRead.word_work fits fuel left)
  intro first valueA
  apply Read.bind_bound (RelocatedRecordRead.word_work fits fuel right)
  intro second valueB
  exact Read.bind_bound (first := portsWork n fuel) (later := 0)
    (measuredPorts_work n (RelocatedRecordRead.word_length valueA)
      (RelocatedRecordRead.word_length valueB)) (fun _ _ => Nat.le_refl 0)

private def copiedZero (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) := do
  let raw ← RelocatedRecordRead.word heap fuel root
  (zeroMask n raw,2*raw.length+1)

private theorem copiedZero_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (copiedZero n heap fuel root).1 = (readWord heap fuel root).bind (zeroMask n) := by
  simp only [copiedZero,Read.bind_value,RelocatedRecordRead.word_value]

private def copiedZeroWork {R : Type*} [Semiring R] (space fuel : R) : R :=
  RelocatedRecordRead.wordWork space fuel+(2*fuel+1)

private theorem copiedZero_work (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (copiedZero n heap fuel root).2 ≤ copiedZeroWork space fuel := by
  unfold copiedZero copiedZeroWork
  apply Read.bind_bound (RelocatedRecordRead.word_work fits fuel address)
  intro raw found
  have size := RelocatedRecordRead.word_length found
  change 2*raw.length+1 ≤ 2*fuel+1
  omega

private def copiedCovers (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  let found := RelocatedRecordRead.list heap (copiedBest n heap fuel) fuel root
  (found.1.map Plan.covers,found.2)

private theorem copiedCovers_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (copiedCovers n heap fuel root).1 =
      (RelocatedReadList.readList heap (bestAt n heap fuel) fuel root).map Plan.covers := by
  simp only [copiedCovers,RelocatedRecordRead.list_value,copiedBest_value]

private def copiedCoversWork {R : Type*} [Semiring R] (space fuel : R) : R :=
  RelocatedRecordRead.listWork space (copiedBestWork space fuel) fuel

private theorem copiedCovers_work (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (copiedCovers n heap fuel root).2 ≤ copiedCoversWork space fuel :=
  RelocatedRecordRead.list_work fits (copiedBest n heap fuel)
    (fun _ index => copiedBest_work n fits fuel index) fuel address

def readCopied (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  let entry := RelocatedRecordRead.cell heap root
  let answer : Read (Plan n) := match entry.1 with
    | some .nil => pure .invalid
    | some (.pair tag body) =>
      let selected := RelocatedRecordRead.cell heap tag
      let plan := match selected.1 with
        | some (.flag false) => copiedInfeasible n heap fuel body
        | some (.flag true) => copiedZero n heap fuel body
        | some .nil => copiedCovers n heap fuel body
        | _ => Read.failure
      (plan.1,selected.2+plan.2+1)
    | _ => Read.failure
  (answer.1,entry.2+answer.2+1)

theorem readCopied_value (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    (readCopied n heap fuel root).1 = read n heap fuel root := by
  cases rootCell : heap[root]? with
  | none => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,Read.failure_value]
  | some initial =>
    cases initial with
    | nil => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,Read.pure_value]
    | flag => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,Read.failure_value]
    | pair tag body =>
      cases tagCell : heap[tag]? with
      | none => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,tagCell,Read.failure_value]
      | some label =>
        cases label with
        | nil => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,tagCell,copiedCovers_value]
        | pair => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,tagCell,Read.failure_value]
        | flag mode =>
          cases mode with
          | false =>
            simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,tagCell,copiedInfeasible_value]
          | true => simp only [readCopied,RelocatedRecordRead.cell_value,read,rootCell,tagCell,copiedZero_value]

def copiedReadWork {R : Type*} [Semiring R] (n space fuel : R) : R :=
  copiedInfeasibleWork n space fuel+copiedZeroWork space fuel+copiedCoversWork space fuel+2*pairFee space

theorem readCopied_work (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (fuel : Nat) (address : root ≤ space) :
    (readCopied n heap fuel root).2 ≤ copiedReadWork n space fuel := by
  have first := RelocatedRecordRead.cell_work fits address
  cases rootCell : heap[root]? with
  | none =>
    simp only [readCopied,RelocatedRecordRead.cell_value,rootCell,Read.failure_charge,copiedReadWork,pairFee]
    omega
  | some initial =>
    cases initial with
    | nil | flag =>
      simp only [readCopied,RelocatedRecordRead.cell_value,rootCell,Read.failure_charge,Read.pure_charge,
        copiedReadWork,pairFee]
      omega
    | pair tag body =>
      obtain ⟨tagWidth,bodyWidth⟩ := fits.fields rootCell
      have tagged := RelocatedRecordRead.cell_work fits (Nat.le_of_lt_succ tagWidth)
      have bodyFit : body ≤ space := Nat.le_of_lt_succ bodyWidth
      have covers := copiedCovers_work n fits fuel bodyFit
      have infeasible := copiedInfeasible_work n fits fuel bodyFit
      have zero := copiedZero_work n fits fuel bodyFit
      cases tagCell : heap[tag]? with
      | none =>
        simp only [readCopied,RelocatedRecordRead.cell_value,rootCell,tagCell,Read.failure_charge,
          copiedReadWork,pairFee]
        omega
      | some label =>
        cases label with
        | nil | pair =>
          simp only [readCopied,RelocatedRecordRead.cell_value,rootCell,tagCell,Read.failure_charge,
            copiedReadWork,pairFee]
          omega
        | flag mode =>
          cases mode <;> simp only [readCopied,RelocatedRecordRead.cell_value,rootCell,tagCell,
            copiedReadWork,pairFee] <;> omega

theorem copiedReadWork_eval (n space fuel : Polynomial Nat) (size : Nat) :
    (copiedReadWork n space fuel).eval size = copiedReadWork (n.eval size) (space.eval size) (fuel.eval size) := by
  simp [copiedReadWork,copiedInfeasibleWork,copiedZeroWork,copiedCoversWork,copiedBestWork,copiedFractionWork,
    pairFee,portsWork,rowWork,valueWork,MeasuredBinaryValue.budget,RelocatedRecordRead.wordWork_eval,
    RelocatedRecordRead.listWork_eval,RelocatedRecordRead.recordBudget_eval]

theorem copiedReadWork_mono {n m space capacity fuel larger : Nat}
    (dimensions : n ≤ m) (extent : space ≤ capacity) (steps : fuel ≤ larger) :
    copiedReadWork n space fuel ≤ copiedReadWork m capacity larger := by
  unfold copiedReadWork copiedInfeasibleWork copiedZeroWork copiedCoversWork copiedBestWork copiedFractionWork
    pairFee portsWork rowWork valueWork MeasuredBinaryValue.budget RelocatedRecordRead.wordWork
    RelocatedRecordRead.listWork RelocatedRecordRead.recordBudget
  dsimp only
  gcongr

private def copiedPairUsing {A : Type} (lookup : Nat → Option Cell × Nat) (root : Nat)
    (use : Nat → Nat → Read A) : Read A :=
  let target := lookup root
  let answer := match target.1 with
    | some (.pair a b) => use a b
    | _ => Read.failure
  (answer.1,target.2+answer.2+1)

private def copiedFractionUsing (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read BinaryRational.Fraction :=
  copiedPairUsing lookup root fun a b => do
    let num ← RelocatedRecordRead.wordUsing lookup fuel a
    let den ← RelocatedRecordRead.wordUsing lookup fuel b
    BinaryRational.fromBits num den

private def copiedBestUsing (n : Nat) (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read (RawRow n) :=
  copiedPairUsing lookup root fun _ next =>
    copiedPairUsing lookup next fun best _ =>
      RelocatedRecordRead.listUsing lookup (copiedFractionUsing lookup fuel) fuel best >>= measuredRow n

private def copiedInfeasibleUsing (n : Nat) (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read (Plan n) :=
  copiedPairUsing lookup root fun a b => do
    let first ← RelocatedRecordRead.wordUsing lookup fuel a
    let second ← RelocatedRecordRead.wordUsing lookup fuel b
    let demand ← measuredPorts n first second
    pure (.infeasible demand)

private def copiedZeroUsing (n : Nat) (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read (Plan n) := do
  let raw ← RelocatedRecordRead.wordUsing lookup fuel root
  (zeroMask n raw,2*raw.length+1)

private def copiedCoversUsing (n : Nat) (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read (Plan n) :=
  let found := RelocatedRecordRead.listUsing lookup (copiedBestUsing n lookup fuel) fuel root
  (found.1.map Plan.covers,found.2)

private def readUsing (n : Nat) (lookup : Nat → Option Cell × Nat) (fuel root : Nat) : Read (Plan n) :=
  let entry := lookup root
  let answer : Read (Plan n) := match entry.1 with
    | some .nil => pure .invalid
    | some (.pair tag body) =>
      let selected := lookup tag
      let plan := match selected.1 with
        | some (.flag false) => copiedInfeasibleUsing n lookup fuel body
        | some (.flag true) => copiedZeroUsing n lookup fuel body
        | some .nil => copiedCoversUsing n lookup fuel body
        | _ => Read.failure
      (plan.1,selected.2+plan.2+1)
    | _ => Read.failure
  (answer.1,entry.2+answer.2+1)

def readCached (n : Nat) (heap : Array Cell) (fuel root : Nat) : Read (Plan n) :=
  let cache := CachedHeapRecords.load heap
  readUsing n (CachedHeapRecords.lookup cache) fuel root

theorem readCached_eq (n : Nat) (heap : Array Cell) (fuel root : Nat) :
    readCached n heap fuel root = readCopied n heap fuel root := by
  change readUsing n (CachedHeapRecords.lookup (CachedHeapRecords.load heap)) fuel root = _
  have lookup : CachedHeapRecords.lookup (CachedHeapRecords.load heap) = RelocatedRecordRead.cell heap :=
    funext (CachedHeapRecords.lookup_eq (CachedHeapRecords.load heap))
  rw [lookup]
  rfl

end DirectedFlowCutGap.RelocatedReadPlan
