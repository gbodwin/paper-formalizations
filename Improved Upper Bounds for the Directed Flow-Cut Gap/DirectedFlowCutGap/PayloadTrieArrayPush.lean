import DirectedFlowCutGap.PayloadTrieCommands
import DirectedFlowCutGap.PreparedLegacyReserveBlock
import DirectedFlowCutGap.CachedHeapCopies

/-! A persistent push is a fresh reservation, two header stores, an ordered
copy of the old slots, and the store of the appended word. -/
namespace DirectedFlowCutGap.PayloadTrieArrayPush

open BinaryArithmetic
open BinaryPayloadStore (Slot Store observe)
open PayloadTrieCommands (Command referenceRun referenceStep)
open PreparedLegacyReserveBlock (encodeCount encodeCount_spec)

private def plusPaid (address : Bits) (offset : ℕ) : Bits × ℕ :=
  let count := encodeCount offset
  let sum := addCanonical address count.1
  (sum.1,count.2+sum.2+4)

private def plus (address : Bits) (offset : ℕ) : Bits := (plusPaid address offset).1

private theorem plus_value (address : Bits) (offset : ℕ) : value (plus address offset) = value address+offset := by
  exact (canonical_values address (encodeCount offset).1).1.trans
    (congrArg (value address+·) (encodeCount_spec offset).1)

def amount (size : ℕ) : Bits := (encodeCount (size+3)).1

private def copiesPaid (source dest : Bits) : ℕ → List Command × ℕ
  | 0 => ([],1)
  | count+1 =>
    let nextSource := addCanonical source [true]
    let nextDest := addCanonical dest [true]
    let rest := copiesPaid nextSource.1 nextDest.1 count
    (.copy source dest::rest.1,nextSource.2+nextDest.2+rest.2+12)

/-- Compute the header and the literal command addresses with the same
charged binary arithmetic used to move a legacy block. -/
def commandsPaid (source base : Bits) (size : ℕ) (word : Bits) : List Command × ℕ :=
  let header := encodeCount (size+1)
  let capacity := plusPaid base 1
  let data := plusPaid base 2
  let copies := copiesPaid source data.1 size
  let final := plusPaid data.1 size
  ([.write base header.1,.write capacity.1 header.1]++copies.1++[.write final.1 word],
    header.2+capacity.2+data.2+copies.2+final.2+4*size+24)

def commands (source base : Bits) (size : ℕ) (word : Bits) : List Command :=
  (commandsPaid source base size word).1

private theorem copies_exact (source dest : Bits) (size : ℕ) :
    (copiesPaid source dest size).1 =
      (PayloadTrieBlockProgram.schedule source dest size).map fun pair => Command.copy pair.1 pair.2 := by
  induction size generalizing source dest with
  | zero => rfl
  | succ size ih => simp [copiesPaid,PayloadTrieBlockProgram.schedule,ih]

private theorem commands_shape (source base : Bits) (size : ℕ) (word : Bits) :
    let header := (encodeCount (size+1)).1
    let data := plus base 2
    commands source base size word = [.write base header,.write (plus base 1) header]++
      (PayloadTrieBlockProgram.schedule source data size).map (fun p => Command.copy p.1 p.2)++
      [.write (plus data size) word] := by
  change (commandsPaid source base size word).1 = _
  simp only [commandsPaid,copies_exact,plus]

def widthBound (source base : Bits) (size : ℕ) (word : Bits) : ℕ :=
  max (max source.length base.length) word.length+3*size+8

private theorem sum_width (first second : Bits) :
    (addCanonical first second).1.length ≤ first.length+second.length+1 := by
  have added := (add_spec false first second).2.1
  have trimmed := (trim_spec (add false first second).1).2.2.1
  have maximum : max first.length second.length ≤ first.length+second.length := max_le (by omega) (by omega)
  exact trimmed.trans (added.trans (by omega))

private theorem plus_width (address : Bits) (offset : ℕ) :
    (plusPaid address offset).1.length ≤ address.length+offset+1 :=
  (sum_width ..).trans (by have width := (encodeCount_spec offset).2.1; omega)

private theorem plus_cost (address : Bits) (offset B : ℕ) (a : address.length ≤ B) (o : offset ≤ B) :
    (plusPaid address offset).2 ≤ 32*(offset+1)^2+32*(B+2)+4 := by
  have ⟨_,width,paid⟩ := encodeCount_spec offset
  have fee := (canonical_charges a (width.trans o)).1
  change (encodeCount offset).2+(addCanonical address (encodeCount offset).1).2+4 ≤ _
  omega

private def Fits (width : ℕ) : Command → Prop
  | .copy first second => first.length ≤ width ∧ second.length ≤ width
  | .write address payload => address.length ≤ width ∧ payload.length ≤ width

private theorem copies_bounds (source dest : Bits) (size B : ℕ)
    (first : source.length+2*size ≤ B) (second : dest.length+2*size ≤ B) :
    (copiesPaid source dest size).1.length = size ∧
    (copiesPaid source dest size).2 ≤ size*(80*(B+2))+1 ∧
    ∀ c ∈ (copiesPaid source dest size).1, Fits B c := by
  induction size generalizing source dest with
  | zero => simp [copiesPaid]
  | succ size ih =>
    have nextSource := sum_width source [true]
    have nextDest := sum_width dest [true]
    simp only [List.length_cons,List.length_nil] at nextSource nextDest
    obtain ⟨count,paid,within⟩ :=
      ih (addCanonical source [true]).1 (addCanonical dest [true]).1 (by omega) (by omega)
    have one : ([true] : Bits).length ≤ B := by change 1 ≤ B; omega
    have paySource := (canonical_charges (show source.length ≤ B by omega) one).1
    have payDest := (canonical_charges (show dest.length ≤ B by omega) one).1
    refine ⟨by simp [copiesPaid,count],?_,?_⟩
    · rw [copiesPaid,Nat.succ_mul]
      dsimp only
      omega
    · intro c present
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨by omega,by omega⟩
      · exact within c later

def generationBudget (width size : ℕ) : ℕ :=
  128*(size+3)^2+80*(size+2)*(width+2)+4*size+512

theorem generation_bounds (source base : Bits) (size : ℕ) (word : Bits) :
    let w := widthBound source base size word
    let created := commandsPaid source base size word
    created.1.length = size+3 ∧ created.2 ≤ generationBudget w size ∧
      ∀ command ∈ created.1, match command with
        | .copy a b => a.length ≤ w ∧ b.length ≤ w
        | .write a payload => a.length ≤ w ∧ payload.length ≤ w := by
  let w := widthBound source base size word
  let data := plusPaid base 2
  let capacity := plusPaid base 1
  let final := plusPaid data.1 size
  let header := encodeCount (size+1)
  have sourceBound := le_trans (le_max_left source.length base.length)
    (le_max_left (max source.length base.length) word.length)
  have baseBound := le_trans (le_max_right source.length base.length)
    (le_max_left (max source.length base.length) word.length)
  have wordBound := le_max_right (max source.length base.length) word.length
  have formula : w = max (max source.length base.length) word.length+3*size+8 := rfl
  have dataWidth : data.1.length ≤ base.length+3 := plus_width base 2
  have capacityWidth : capacity.1.length ≤ base.length+2 := plus_width base 1
  have endWidth : final.1.length ≤ data.1.length+size+1 := plus_width data.1 size
  have headerWidth : header.1.length ≤ size+1 := (encodeCount_spec _).2.1
  obtain ⟨count,paid,all⟩ := copies_bounds source data.1 size w (by omega) (by omega)
  have headerFee : header.2 ≤ 32*(size+2)^2 := (encodeCount_spec _).2.2
  have capFee : capacity.2 ≤ 32*(1+1)^2+32*(w+2)+4 := plus_cost base 1 w (by omega) (by omega)
  have dataFee : data.2 ≤ 32*(2+1)^2+32*(w+2)+4 := plus_cost base 2 w (by omega) (by omega)
  have lastFee : final.2 ≤ 32*(size+1)^2+32*(w+2)+4 := plus_cost data.1 size w (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · change ([Command.write base header.1,Command.write capacity.1 header.1]++
      (copiesPaid source data.1 size).1++[Command.write final.1 word]).length = size+3
    simp only [List.length_append,List.length_cons,List.length_nil,count]
    omega
  · change header.2+capacity.2+data.2+(copiesPaid source data.1 size).2+final.2+4*size+24 ≤
      generationBudget w size
    unfold generationBudget
    nlinarith
  · intro c present
    change c ∈ [.write base header.1,.write capacity.1 header.1]++
      (copiesPaid source data.1 size).1++[.write final.1 word] at present
    change Fits w c
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with ((rfl | rfl) | later) | rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    · exact all c later
    · exact ⟨by omega,by omega⟩

def Represents (s : Store) (base : ℕ) (xs : Array Bits) : Prop :=
  observe base s.slots = some (encodeCount xs.size).1 ∧
  observe (base+1) s.slots = some (encodeCount xs.size).1 ∧
  BinaryPayloadBlockMove.Segment (base+2) s.slots xs.toList

private theorem reference_append (xs ys : List Command) (s : Store) :
    referenceRun (xs++ys) s = (referenceRun xs s).bind (referenceRun ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons first other ih =>
    simp only [List.cons_append,referenceRun]
    cases referenceStep s first with
    | none => rfl
    | some next => exact ih next

private theorem reference_copies (a b : Bits) (count : ℕ) (s : Store) :
    referenceRun ((PayloadTrieBlockProgram.schedule a b count).map fun p => Command.copy p.1 p.2) s =
      (BinaryPayloadBlockMove.run a b s count).1 := by
  induction count generalizing a b s with
  | zero => rfl
  | succ count ih =>
    simp only [PayloadTrieBlockProgram.schedule,List.map_cons,referenceRun,referenceStep]
    rw [BinaryPayloadBlockMove.run,BinaryPayloadBlockMove.run]
    dsimp only
    cases read : (BinaryPayloadStore.read a s.slots).1 with
    | none => rfl
    | some word =>
      dsimp only
      cases written : (BinaryPayloadStore.write s b word).1 with
      | none => rfl
      | some next => exact ih _ _ next

private def placed (s : Store) (address word : Bits) : Store :=
  ⟨s.next,⟨address,word⟩::s.slots⟩

private theorem place (s : Store) (address word : Bits) (reserved : value address < value s.next) :
    referenceStep s (.write address word) = some (placed s address word) := by
  rw [referenceStep,BinaryPayloadStore.write_value,ite_eq_left reserved]
  rfl

private theorem observed_place (s : Store) (address word : Bits) (query : ℕ) :
    observe query (placed s address word).slots =
      if value address = query then some word else observe query s.slots := rfl

theorem push (legacy : Store) (source : Bits) (xs : Array Bits) (word : Bits)
    (initialized : BinaryPayloadBlockMove.Segment (value source) legacy.slots xs.toList)
    (before : value source+xs.size ≤ value legacy.next) :
    let reserved := (BinaryPayloadStore.allocate legacy (amount xs.size)).1
    ∃ out, referenceRun (commands source reserved.2 xs.size word) reserved.1 = some out ∧
      Represents out (value reserved.2) (xs.push word) ∧
      out.next = reserved.1.next ∧
      value out.next = value legacy.next+xs.size+3 ∧
      (∀ address : ℕ, address < value legacy.next ∨ value legacy.next+xs.size+3 ≤ address →
        observe address out.slots = observe address legacy.slots) ∧
      CachedHeapCopies.PushExec xs word (xs.push word) (CachedHeapCopies.pushTrace xs word) := by
  let reserved := (BinaryPayloadStore.allocate legacy (amount xs.size)).1
  let header := (encodeCount (xs.size+1)).1
  let capacity := plus reserved.2 1
  let data := plus reserved.2 2
  let last := plus data xs.size
  let first := placed reserved.1 reserved.2 header
  let second := placed first capacity header
  have ⟨extend,slots,originalBase⟩ := BinaryPayloadStore.allocate_value legacy (amount xs.size)
  change value reserved.1.next = value legacy.next+value (amount xs.size) at extend
  change reserved.1.slots = legacy.slots at slots
  change reserved.2 = legacy.next at originalBase
  have count : value (amount xs.size) = xs.size+3 := (encodeCount_spec _).1
  rw [count] at extend
  have base : value reserved.2 = value legacy.next := congrArg value originalBase
  have cap : value capacity = value legacy.next+1 := (plus_value _ _).trans (by rw [base])
  have dataStart : value data = value legacy.next+2 := (plus_value _ _).trans (by rw [base])
  have tail : value last = value legacy.next+2+xs.size := (plus_value _ _).trans (by rw [dataStart])
  have firstWrite := place reserved.1 reserved.2 header (by omega)
  have secondWrite := place first capacity header (by change value capacity < value reserved.1.next; omega)
  have sourceIntact (q : ℕ) (outside : q < value legacy.next ∨ value legacy.next+xs.size+3 ≤ q) :
      observe q second.slots = observe q legacy.slots := by
    have neqBase : value reserved.2 ≠ q := by omega
    have neqCap : value capacity ≠ q := by omega
    change observe q (placed first capacity header).slots = _
    rw [observed_place,ite_eq_right neqCap]
    change observe q (placed reserved.1 reserved.2 header).slots = _
    rw [observed_place,ite_eq_right neqBase,slots]
  have ready : BinaryPayloadBlockMove.Segment (value source) second.slots xs.toList := by
    intro i within
    have bound : i < xs.size := by simpa only [Array.length_toList] using within
    rw [sourceIntact _ (.inl (by omega))]
    exact initialized i within
  have separated : value source+xs.toList.length ≤ value data := by
    rw [Array.length_toList]
    omega
  have destinationFits : value data+xs.toList.length ≤ value second.next := by
    rw [Array.length_toList]
    change value data+xs.size ≤ value reserved.1.next
    omega
  obtain ⟨copied,copiedExact,limit,contents,framed⟩ :=
    BinaryPayloadBlockMove.run_preserves source data second xs.toList separated destinationFits ready
  rw [Array.length_toList] at copiedExact framed
  have keptExtent : value copied.next = value legacy.next+xs.size+3 := by
    rw [limit]
    exact extend
  have stored := place copied last word (by omega)
  refine ⟨placed copied last word,?_,?_,limit,keptExtent,?_,CachedHeapCopies.push_exec xs word⟩
  · rw [commands_shape]
    change referenceRun ([.write reserved.2 header,.write capacity header]++
      (PayloadTrieBlockProgram.schedule source data xs.size).map (fun p => Command.copy p.1 p.2)++
      [.write last word]) reserved.1 = _
    rw [reference_append,reference_append]
    have headers : referenceRun [.write reserved.2 header,.write capacity header] reserved.1 = some second := by
      rw [referenceRun,firstWrite]
      change referenceRun [.write capacity header] first = some second
      rw [referenceRun,secondWrite]
      rfl
    rw [headers]
    change ((referenceRun ((PayloadTrieBlockProgram.schedule source data xs.size).map
      (fun p => Command.copy p.1 p.2)) second).bind (referenceRun [.write last word])) = _
    rw [reference_copies,copiedExact]
    change (referenceStep copied (.write last word)).bind some = _
    rw [stored]
    rfl
  · change observe (value reserved.2) (placed copied last word).slots = some _ ∧ _
    have headSpec (q : ℕ) (below : q < value data) (different : value last ≠ q) :
        observe q (placed copied last word).slots = observe q second.slots := by
      rw [observed_place,ite_eq_right different,framed _ (.inl below)]
    refine ⟨?_,?_,?_⟩
    · rw [headSpec (value reserved.2) (by omega) (by omega)]
      change observe (value reserved.2) (placed first capacity header).slots = _
      rw [observed_place,ite_eq_right (by omega)]
      change observe (value reserved.2) (placed reserved.1 reserved.2 header).slots = _
      rw [observed_place,ite_eq_left rfl]
      simp only [header,Array.size_push]
    · rw [headSpec (value reserved.2+1) (by omega) (by omega)]
      change observe (value reserved.2+1) (placed first capacity header).slots = _
      rw [observed_place,ite_eq_left (by omega)]
      simp only [header,Array.size_push]
    · intro i within
      have total : i < xs.size+1 := by simpa only [Array.length_toList,Array.size_push] using within
      have atSlot : value reserved.2+2+i = value data+i := by omega
      rw [atSlot,observed_place]
      by_cases original : i < xs.size
      · have inOld : i < xs.toList.length := by simpa only [Array.length_toList] using original
        rw [ite_eq_right (by omega),contents i inOld]
        simp [Array.toList_push,List.getElem_append_left inOld]
      · have atEnd : i = xs.size := by omega
        rw [ite_eq_left (by omega)]
        simp [Array.toList_push,atEnd]
  · intro address outside
    rw [observed_place,ite_eq_right (by omega)]
    rw [framed address (by omega)]
    exact sourceIntact address outside

end DirectedFlowCutGap.PayloadTrieArrayPush
