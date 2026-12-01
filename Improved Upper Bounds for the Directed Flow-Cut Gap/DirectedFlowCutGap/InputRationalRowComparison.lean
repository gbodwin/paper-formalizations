import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.CanonicalRationalSum
import DirectedFlowCutGap.SourceRowTableProgram
import DirectedFlowCutGap.HeapPairEmit
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Two rational rows are read, summed, and compared in the same retained
machine run. The emitted flag determines whether the first row wins. -/
namespace DirectedFlowCutGap.InputRationalRowComparison

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open BinaryRational (Fraction StoredBounded)
open CanonicalRationalSum (StoredList)
open PhysicalCoverAccess (Read)
open Polynomial

private def readLeft (q : Fin 32) : Fin 540 := ⟨q.val,by omega⟩
private def sumLeft (q : Fin 158) : Fin 540 := ⟨q.val+32,by omega⟩
private def readRight (q : Fin 32) : Fin 540 := ⟨q.val+190,by omega⟩
private def sumRight (q : Fin 158) : Fin 540 := ⟨q.val+222,by omega⟩
private def comparison (q : Fin 158) : Fin 540 := ⟨q.val+380,by omega⟩

def program : Program 540 := fun q =>
  if q.val=31 then .move .r0 .r3 188
  else if q.val=189 then .move .r2 .r3 220
  else if q.val=221 then .move .r0 .r3 378
  else if q.val=379 then .move .r1 .r3 538
  else if q.val=537 then .emit .r3 539
  else if q.val=538 then .move .r0 .r2 524
  else if h : q.val<32 then
    ReferenceProgramLabels.instruction readLeft (SourceRowTableProgram.program ⟨q.val,h⟩)
  else if h : q.val<190 then
    ReferenceProgramLabels.instruction sumLeft (CanonicalRationalSum.program ⟨q.val-32,by omega⟩)
  else if h : q.val<222 then
    ReferenceProgramLabels.instruction readRight (SourceRowTableProgram.program ⟨q.val-190,by omega⟩)
  else if h : q.val<380 then
    ReferenceProgramLabels.instruction sumRight (CanonicalRationalSum.program ⟨q.val-222,by omega⟩)
  else if h : q.val<538 then
    ReferenceProgramLabels.instruction comparison (RationalComparisonProgram.program ⟨q.val-380,by omega⟩)
  else .halt

private theorem readLeft_slots (q : Fin 32) (active : SourceRowTableProgram.program q ≠ .halt) :
    program (readLeft q) = ReferenceProgramLabels.instruction readLeft (SourceRowTableProgram.program q) := by
  have last : q.val ≠ 31 := fun h => active (show SourceRowTableProgram.program q = .halt by
    rw [show q = 31 from Fin.ext h]; rfl)
  simp [program,readLeft,last,q.isLt,show q.val ≠ 189 by omega,show q.val ≠ 221 by omega,
    show q.val ≠ 379 by omega,show q.val ≠ 537 by omega,show q.val ≠ 538 by omega]

private theorem sumLeft_slots (q : Fin 158) (active : CanonicalRationalSum.program q ≠ .halt) :
    program (sumLeft q) = ReferenceProgramLabels.instruction sumLeft (CanonicalRationalSum.program q) := by
  have last : q.val+32 ≠ 189 := fun h => active (show CanonicalRationalSum.program q = .halt by
    rw [show q = 157 from Fin.ext (by omega)]; rfl)
  simp [program,sumLeft,last,show q.val+32 ≠ 31 by omega,show q.val+32 ≠ 221 by omega,
    show q.val+32 ≠ 379 by omega,show q.val+32 ≠ 537 by omega,show q.val+32 ≠ 538 by omega,
    show ¬q.val+32<32 by omega,show q.val+32<190 by omega]

private theorem readRight_slots (q : Fin 32) (active : SourceRowTableProgram.program q ≠ .halt) :
    program (readRight q) = ReferenceProgramLabels.instruction readRight (SourceRowTableProgram.program q) := by
  have last : q.val+190 ≠ 221 := fun h => active (show SourceRowTableProgram.program q = .halt by
    rw [show q = 31 from Fin.ext (by omega)]; rfl)
  simp [program,readRight,last,show q.val+190 ≠ 31 by omega,show q.val+190 ≠ 189 by omega,
    show q.val+190 ≠ 379 by omega,show q.val+190 ≠ 537 by omega,show q.val+190 ≠ 538 by omega,
    show ¬q.val+190<32 by omega,show ¬q.val+190<190 by omega,show q.val+190<222 by omega]

private theorem sumRight_slots (q : Fin 158) (active : CanonicalRationalSum.program q ≠ .halt) :
    program (sumRight q) = ReferenceProgramLabels.instruction sumRight (CanonicalRationalSum.program q) := by
  have last : q.val+222 ≠ 379 := fun h => active (show CanonicalRationalSum.program q = .halt by
    rw [show q = 157 from Fin.ext (by omega)]; rfl)
  simp [program,sumRight,last,show q.val+222 ≠ 31 by omega,show q.val+222 ≠ 189 by omega,
    show q.val+222 ≠ 221 by omega,show q.val+222 ≠ 537 by omega,show q.val+222 ≠ 538 by omega,
    show ¬q.val+222<32 by omega,show ¬q.val+222<190 by omega,show ¬q.val+222<222 by omega,
    show q.val+222<380 by omega]

private theorem compare_slots (q : Fin 158) (active : RationalComparisonProgram.program q ≠ .halt) :
    program (comparison q) = ReferenceProgramLabels.instruction comparison (RationalComparisonProgram.program q) := by
  have last : q.val+380 ≠ 537 := fun h => active (show RationalComparisonProgram.program q = .halt by
    rw [show q = 157 from Fin.ext (by omega)]; rfl)
  simp [program,comparison,last,show q.val+380 ≠ 31 by omega,show q.val+380 ≠ 189 by omega,
    show q.val+380 ≠ 221 by omega,show q.val+380 ≠ 379 by omega,show q.val+380 ≠ 538 by omega,
    show ¬q.val+380<32 by omega,show ¬q.val+380<190 by omega,show ¬q.val+380<222 by omega,
    show ¬q.val+380<380 by omega,show q.val+380<538 by omega]

private def rowFields (row : List Fraction) : List (Bits × Bits) :=
  row.map fun f => (f.num,f.den)

def encodeRow (row : List Fraction) : Bits := SourceRowTableProgram.encode (rowFields row)

def encode (left right : List Fraction) : Bits := encodeRow left ++ encodeRow right

private abbrev total (row : List Fraction) : Fraction := (BinaryFractionalRows.sum row).1

def instructions (left right : List Fraction) : ℕ :=
  SourceRowTableProgram.steps (rowFields left)+1+1+
    (1+CanonicalRationalSum.steps left)+1+
    (SourceRowTableProgram.steps (rowFields right)+1)+1+
    (1+CanonicalRationalSum.steps right)+1+1+
    RationalComparisonProgram.instructions (total left) (total right)+1

def events (left right : List Fraction) : List Event :=
  (encode left right).map Event.request ++ [Event.emit (BinaryRational.le (total left) (total right)).1]

private def state (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 540) :
    NaturalState 540 := ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

def initial (source : Bits) : BitState 540 := ⟨[],[],⟨[],[],[],[]⟩,[],30,source⟩

private theorem table_stored {heap : NaturalHeap} {root : ℕ} (row : List Fraction)
    (table : WordPairTableRead.Table heap root (rowFields row)) : StoredList heap root row := by
  induction row generalizing root with
  | nil =>
    cases table with
    | nil found => exact .nil found
  | cons field rest ih =>
    change WordPairTableRead.Table heap root ((field.num,field.den)::rowFields rest) at table
    cases table with
    | cons link pair num den tail => exact .cons link ⟨_,_,pair,num,den⟩ (ih tail)

private theorem source_row (row : List Fraction) (heap : NaturalHeap) (next a b c d : ℕ)
    (dense : next = heap.length) (suffix : Bits) :
    ∃ ext root, ext.length = SourceRowTableProgram.cells (rowFields row) ∧
      NaturalRun SourceRowTableProgram.program (SourceRowTableProgram.steps (rowFields row)+1)
        (SourceRowTableProgram.state heap next a b c d [] (encodeRow row++suffix) 30)
        ((encodeRow row).map Event.request)
        (SourceRowTableProgram.state (heap++ext) (next+ext.length) a b c root [] suffix 31) ∧
      StoredList (heap++ext) root row := by
  obtain ⟨ext,root,len,read,rep⟩ := SourceRowTableProgram.read_return (rowFields row) suffix
    heap next a b c d dense ⟨a,b,c,d⟩ 31 []
  have start : tickNatural SourceRowTableProgram.program
      (SourceRowTableProgram.state heap next a b c d [] (encodeRow row++suffix) 30) =
      some ⟨SourceRowTableProgram.state heap next a b c d [⟨31,.r3,⟨a,b,c,d⟩⟩]
        (encodeRow row++suffix) 0,[],0⟩ := rfl
  refine ⟨ext,root,len,?_ ,table_stored row rep⟩
  rw [len]
  simpa only [encodeRow,Nat.add_comm,List.nil_append] using NaturalRun.step start read

private theorem stored_sum (row : List Fraction) (heap : NaturalHeap) (next a b c d : ℕ)
    (dense : next = heap.length) (stored : StoredList heap a row) (suffix : Bits) :
    ∃ ext root, NaturalRun CanonicalRationalSum.program (1+CanonicalRationalSum.steps row)
      (CanonicalRationalSum.state heap next a b c d [] suffix 156) []
      (CanonicalRationalSum.state (heap++ext) (next+ext.length) a b c root [] suffix 157) ∧
      RationalComparisonProgram.Stored (heap++ext) root (total row) := by
  obtain ⟨ext,root,_,run,result⟩ := CanonicalRationalSum.sum_high
    (CanonicalRationalSum.state heap next a b c d [] suffix 156) rfl dense stored rfl
  exact ⟨ext,root,run,result⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem run_high (left right : List Fraction) (suffix : Bits) :
    ∃ out, NaturalRun program (instructions left right)
        (eraseState (initial (encode left right++suffix))) (events left right) out ∧
      out.pc = 539 ∧ out.source = suffix ∧ tickNatural program out = none := by
  let rightSource := encodeRow right++suffix
  obtain ⟨readA,addrA,_,localA,rowA⟩ := source_row left [] 0 0 0 0 0 rfl rightSource
  let heapA : NaturalHeap := []++readA
  let nextA := 0+readA.length
  have denseA : nextA = heapA.length := by simp [nextA,heapA]
  have traceA : NaturalRun program (SourceRowTableProgram.steps (rowFields left)+1)
      (eraseState (initial (encode left right++suffix))) ((encodeRow left).map Event.request)
      (state heapA nextA 0 0 0 addrA rightSource 31) := by
    have initialState : eraseState (initial (encode left right++suffix)) =
        state [] 0 0 0 0 0 (encode left right++suffix) 30 := rfl
    rw [initialState]
    simpa [ReferenceProgramLabels.state,SourceRowTableProgram.state,readLeft,state,
      encode,rightSource,List.append_assoc,heapA,nextA]
      using ReferenceProgramLabels.run readLeft SourceRowTableProgram.program program readLeft_slots localA
  have moveA : tickNatural program (state heapA nextA 0 0 0 addrA rightSource 31) =
      some ⟨state heapA nextA addrA 0 0 addrA rightSource 188,[],0⟩ := rfl
  obtain ⟨sumA,rootA,summedA,totalA⟩ := stored_sum left heapA nextA addrA 0 0 addrA denseA rowA rightSource
  let heapB := heapA++sumA
  let nextB := nextA+sumA.length
  have denseB : nextB = heapB.length := by simp [nextB,heapB,denseA]
  have traceSumA : NaturalRun program (1+CanonicalRationalSum.steps left)
      (state heapA nextA addrA 0 0 addrA rightSource 188) []
      (state heapB nextB addrA 0 0 rootA rightSource 189) :=
    ReferenceProgramLabels.run sumLeft CanonicalRationalSum.program program sumLeft_slots summedA
  have keepA : tickNatural program (state heapB nextB addrA 0 0 rootA rightSource 189) =
      some ⟨state heapB nextB addrA 0 rootA rootA rightSource 220,[],0⟩ := rfl
  obtain ⟨readB,addrB,_,localB,rowB⟩ := source_row right heapB nextB addrA 0 rootA rootA denseB suffix
  let heapC := heapB++readB
  let nextC := nextB+readB.length
  have denseC : nextC = heapC.length := by simp [nextC,heapC,denseB]
  have traceB : NaturalRun program (SourceRowTableProgram.steps (rowFields right)+1)
      (state heapB nextB addrA 0 rootA rootA rightSource 220) ((encodeRow right).map Event.request)
      (state heapC nextC addrA 0 rootA addrB suffix 221) :=
    ReferenceProgramLabels.run readRight SourceRowTableProgram.program program readRight_slots localB
  have moveB : tickNatural program (state heapC nextC addrA 0 rootA addrB suffix 221) =
      some ⟨state heapC nextC addrB 0 rootA addrB suffix 378,[],0⟩ := rfl
  obtain ⟨sumB,rootB,summedB,totalB⟩ := stored_sum right heapC nextC addrB 0 rootA addrB denseC rowB suffix
  let heapD := heapC++sumB
  let nextD := nextC+sumB.length
  have denseD : nextD = heapD.length := by simp [nextD,heapD,denseC]
  have traceSumB : NaturalRun program (1+CanonicalRationalSum.steps right)
      (state heapC nextC addrB 0 rootA addrB suffix 378) []
      (state heapD nextD addrB 0 rootA rootB suffix 379) :=
    ReferenceProgramLabels.run sumRight CanonicalRationalSum.program program sumRight_slots summedB
  have keepB : tickNatural program (state heapD nextD addrB 0 rootA rootB suffix 379) =
      some ⟨state heapD nextD addrB rootB rootA rootB suffix 538,[],0⟩ := rfl
  have arrange : tickNatural program (state heapD nextD addrB rootB rootA rootB suffix 538) =
      some ⟨state heapD nextD rootA rootB rootA rootB suffix 524,[],0⟩ := rfl
  have backedA : RationalComparisonProgram.Stored heapD rootA (total left) :=
    RationalComparisonProgram.stored_extend (RationalComparisonProgram.stored_extend totalA readB) sumB
  let start := RationalComparisonProgram.state heapD nextD rootA rootB rootA rootB [] suffix 144
  obtain ⟨done,compared,flag,_,_,source,_,pc,_,_,_⟩ :=
    RationalComparisonProgram.run_high (total left) (total right) start rfl denseD backedA totalB rfl
  let before := ReferenceProgramLabels.state comparison done
  let terminal : NaturalState 540 := {before with pc := 539}
  have lastPc : before.pc = 537 := congrArg comparison pc
  have mark : before.heap[before.registers.d]? = some (.flag (BinaryRational.le (total left) (total right)).1) := flag
  have out : tickNatural program before = some ⟨terminal,[.emit (BinaryRational.le (total left) (total right)).1],0⟩ := by
    have slot : program 537 = .emit .r3 539 := rfl
    simp [tickNatural,lastPc,slot,Registers.get,mark,terminal]
  have comparedHere : NaturalRun program (RationalComparisonProgram.instructions (total left) (total right))
      (state heapD nextD rootA rootB rootA rootB suffix 524) [] before :=
    ReferenceProgramLabels.run comparison RationalComparisonProgram.program program compare_slots compared
  have finish := HeapPairEmit.run_append comparedHere (NaturalRun.step out (.done _))
  have back := HeapPairEmit.run_append traceB (.step moveB (HeapPairEmit.run_append traceSumB
    (.step keepB (.step arrange finish))))
  have all := HeapPairEmit.run_append traceA (.step moveA (HeapPairEmit.run_append traceSumA
    (.step keepA back)))
  have recover {steps : ℕ} {trace : List Event}
      (ran : NaturalRun program steps (eraseState (initial (encode left right++suffix))) trace terminal)
      (count : steps = instructions left right) (order : trace = events left right) :
      NaturalRun program (instructions left right) (eraseState (initial (encode left right++suffix)))
        (events left right) terminal := by
    rw [← count,← order]
    exact ran
  refine ⟨terminal,recover all ?_ ?_,rfl,source,?_⟩
  · unfold instructions
    omega
  · simp only [events,encode,List.map_append,List.append_assoc,List.nil_append,List.append_nil]
  · have slot : program 539 = .halt := rfl
    simp [tickNatural,terminal,slot]
theorem compare_bit (left right : List Fraction) (suffix : Bits) :
    ∃ charge out, Run program (instructions left right) charge
        (initial (encode left right++suffix)) (events left right) out ∧
      out.pc = 539 ∧ out.source = suffix ∧ (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 540 1 0 (instructions left right) := by
  obtain ⟨_,high,pc,source,halt⟩ := run_high left right suffix
  have fits : (initial (encode left right++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,ran,erased,stop,paid,tape⟩ := terminating_simulation fits high halt
  exact ⟨charge,out,ran,(congrArg State.pc erased).trans pc,tape.trans source,stop,paid⟩

private theorem row_bits (row : List Fraction) (width : ℕ)
    (stored : ∀ field ∈ row, StoredBounded field width) :
    SourceRowTableProgram.bits (rowFields row) ≤ row.length*(2*width) := by
  induction row with
  | nil => simp [rowFields,SourceRowTableProgram.bits]
  | cons a tail ih =>
    have field := stored a List.mem_cons_self
    have later := ih (fun x found => stored x (List.mem_cons_of_mem _ found))
    simp only [rowFields,List.map_cons,SourceRowTableProgram.bits,List.length_cons,Nat.add_mul,Nat.one_mul]
    change SourceRowTableProgram.bits (rowFields tail) ≤ tail.length*(2*width) at later
    exact (Nat.add_le_add (Nat.add_le_add field.1 field.2) later).trans_eq (by omega)

private theorem rowFields_length (row : List Fraction) : (rowFields row).length = row.length :=
  List.length_map (fun f : Fraction => (f.num,f.den))

private theorem table_length (fields : List (Bits × Bits)) :
    (SourceRowTableProgram.encode fields).length = 2*SourceRowTableProgram.bits fields+3*fields.length+1 := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨_,_⟩ := field
    simp only [SourceRowTableProgram.encode,List.length_cons,List.length_append,
      SelfDelimitedWordProgram.encode_length,SourceRowTableProgram.bits,ih]
    omega

private theorem source_paid {row : List Fraction} {count width : ℕ} (short : row.length ≤ count)
    (fits : ∀ x ∈ row, StoredBounded x width) :
    SourceRowTableProgram.steps (rowFields row)+1 ≤ 12*count*width+22*count+5 := by
  have bits := (row_bits row width fits).trans (Nat.mul_le_mul_right (2*width) short)
  simp only [SourceRowTableProgram.steps,rowFields_length]
  have scaled := Nat.mul_le_mul_left 6 bits
  have countScaled := Nat.mul_le_mul_left 22 short
  calc
    _ ≤ 6*(count*(2*width))+22*count+5 := by omega
    _ = _ := by ring

private theorem source_width {row : List Fraction} {count width : ℕ} (short : row.length ≤ count)
    (fits : ∀ x ∈ row, StoredBounded x width) :
    (encodeRow row).length ≤ 4*count*width+3*count+1 := by
  have bits := (row_bits row width fits).trans (Nat.mul_le_mul_right (2*width) short)
  simp only [encodeRow,table_length,rowFields_length]
  calc
    _ ≤ 2*(count*(2*width))+3*count+1 := by omega
    _ = _ := by ring

private def sumAllowance {R : Type*} [Semiring R] (count width : R) : R :=
  count*(720000*((count+1)*(width+1)+1)^2+10)+7

private theorem sum_paid {row : List Fraction} {count width : ℕ} (short : row.length ≤ count)
    (fits : ∀ x ∈ row, StoredBounded x width) :
    1+CanonicalRationalSum.steps row ≤ sumAllowance count width := by
  refine (CanonicalRationalSum.steps_bound row width fits).trans ?_
  unfold CanonicalRationalSum.instructionBound sumAllowance
  gcongr

def fuelBudget {R : Type*} [Semiring R] (count width : R) : R :=
  2*(12*count*width+22*count+5)+2*sumAllowance count width+
    400*(4*(count*(width+1)+1)+1)^2+6

theorem instructions_le (left right : List Fraction) {count width : ℕ}
    (leftSize : left.length ≤ count) (rightSize : right.length ≤ count)
    (leftFits : ∀ x ∈ left, StoredBounded x width)
    (rightFits : ∀ x ∈ right, StoredBounded x width) :
    instructions left right ≤ fuelBudget count width := by
  have rawL := BinaryFractionalRows.sum_stored_bound left width
    (fun price inRow => BinaryFractionalRows.stored_raw_bound (leftFits price inRow))
  have rawR := BinaryFractionalRows.sum_stored_bound right width
    (fun price inRow => BinaryFractionalRows.stored_raw_bound (rightFits price inRow))
  have leftWidth := Nat.add_le_add_right (Nat.mul_le_mul_right (width+1) leftSize) 1
  have rightWidth := Nat.add_le_add_right (Nat.mul_le_mul_right (width+1) rightSize) 1
  obtain ⟨numL,denL⟩ := rawL
  obtain ⟨numR,denR⟩ := rawR
  have comparisonWidth :
      RationalComparisonProgram.inputSize (total left) (total right) ≤ 4*(count*(width+1)+1)+1 := by
    dsimp only [RationalComparisonProgram.inputSize,total]
    omega
  have cost := (RationalComparisonProgram.instructions_bound (total left) (total right)).trans
    (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left comparisonWidth 2))
  have readL := source_paid leftSize leftFits
  have readR := source_paid rightSize rightFits
  have sumL := sum_paid leftSize leftFits
  have sumR := sum_paid rightSize rightFits
  unfold instructions fuelBudget
  omega

private def hasPrefix : ℕ → Bits → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, _::tail => hasPrefix n tail

private theorem hasPrefix_iff (n : ℕ) (source : Bits) : hasPrefix n source = true ↔ n ≤ source.length := by
  induction n generalizing source with
  | zero => simp [hasPrefix]
  | succ n ih =>
    cases source with
    | nil => simp [hasPrefix]
    | cons next tail => simpa only [hasPrefix,List.length_cons,Nat.succ_le_succ_iff] using ih tail

def observe (source : Bits) (fuel : ℕ) : Read (Bool × Bits) :=
  match AddressedExecutionReadback.execute program fuel (initial source) with
  | none => (none,4)
  | some finished =>
    let value :=
      if finished.state.pc = 539 ∧ hasPrefix (finished.events.length-1) source = true then
        match finished.events.getLast? with
        | some (.emit bit) => some (bit,finished.state.source)
        | _ => none
      else none
    (value,finished.operations+8*finished.events.length+8)

def observationBudget {R : Type*} [Semiring R] (count width : R) : R :=
  let fuel := fuelBudget count width
  684*fuel*(1+2*fuel+1)^2+684*(1+fuel+1)*(fuel+1)+
    12*(2*(4*count*width+3*count+1)+1)+8*(fuel+1)+8

theorem observationBudget_eval (count width : Polynomial ℕ) (size : ℕ) :
    (observationBudget count width).eval size = observationBudget (count.eval size) (width.eval size) := by
  simp only [observationBudget,fuelBudget,sumAllowance,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

private theorem terminal_mono {actual fuel : ℕ} (enough : actual ≤ fuel) :
    completeBound 540 1 0 actual ≤ completeBound 540 1 0 fuel := by
  unfold completeBound runBound stepBound
  gcongr

set_option maxRecDepth 2048 in
private theorem observe_with_fuel (left right : List Fraction) (suffix : Bits) (fuel : ℕ)
    (enough : instructions left right ≤ fuel) :
    let result := observe (encode left right++suffix) fuel
    result.1 = some ((BinaryRational.le (total left) (total right)).1,suffix) ∧
      result.2 ≤ completeBound 540 1 0 fuel+12*((encode left right).length+1)+8*(fuel+1)+8 := by
  obtain ⟨charge,out,ran,pc,tape,stop,paid⟩ := compare_bit left right suffix
  have found := AddressedExecutionReadback.execute_exact ran stop fuel enough
  have allRequests :
      hasPrefix ((events left right).length-1) (encode left right++suffix) = true := by
    rw [hasPrefix_iff]
    simp only [events,List.length_append,List.length_map,List.length_singleton,Nat.add_sub_cancel]
    exact Nat.le_add_right _ _
  simp only [observe,found]
  rw [ite_eq_left (And.intro pc allRequests)]
  simp only [events,List.getLast?_append,List.getLast?_singleton,tape,
    List.length_append,List.length_map,List.length_singleton]
  refine ⟨rfl,?_⟩
  have accounting := paid.trans (terminal_mono enough)
  omega

private theorem observed_cost_le {count width : ℕ} {sourceLength : ℕ}
    (fits : sourceLength ≤ 2*(4*count*width+3*count+1)+1) :
    completeBound 540 1 0 (fuelBudget count width)+12*sourceLength+
      8*(fuelBudget count width+1)+8 ≤ observationBudget count width := by
  have expanded (t : ℕ) : completeBound 540 1 0 t =
      684*t*(1+2*t+1)^2+684*(1+t+1)*(t+1) := by
    simp only [completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
  simp only [expanded,observationBudget]
  gcongr

theorem observe_spec (left right : List Fraction) (suffix : Bits) {count width : ℕ}
    (leftSize : left.length ≤ count) (rightSize : right.length ≤ count)
    (leftFits : ∀ x ∈ left, StoredBounded x width)
    (rightFits : ∀ x ∈ right, StoredBounded x width) :
    let result := observe (encode left right++suffix) (fuelBudget count width)
    result.1 = some ((BinaryRational.le (total left) (total right)).1,suffix) ∧
      result.2 ≤ observationBudget count width := by
  have enough := instructions_le left right leftSize rightSize leftFits rightFits
  obtain ⟨same,paid⟩ := observe_with_fuel left right suffix _ enough
  have shortL := source_width leftSize leftFits
  have shortR := source_width rightSize rightFits
  have span : (encode left right).length+1 ≤ 2*(4*count*width+3*count+1)+1 := by
    rw [encode,List.length_append]
    omega
  exact ⟨same,paid.trans (observed_cost_le span)⟩

private def packWord (suffix : Bits) : Bits → Bits × ℕ
  | [] => (false::suffix,2)
  | bit::tail =>
    let emitted := packWord suffix tail
    (true::bit::emitted.1,emitted.2+4)

private theorem packWord_spec (suffix word : Bits) :
    packWord suffix word = (SelfDelimitedWordProgram.encode word++suffix,4*word.length+2) := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    simp only [packWord,ih,SelfDelimitedWordProgram.encode,List.cons_append,List.length_cons]
    congr 1

private def packRow (suffix : Bits) : List Fraction → Bits × ℕ
  | [] => (false::suffix,2)
  | field::tail =>
    let later := packRow suffix tail
    let denominator := packWord later.1 field.den
    let numerator := packWord denominator.1 field.num
    (true::numerator.1,later.2+denominator.2+numerator.2+4)

private theorem packRow_spec (suffix : Bits) (row : List Fraction) :
    packRow suffix row =
      (encodeRow row++suffix,4*SourceRowTableProgram.bits (rowFields row)+8*row.length+2) := by
  induction row with
  | nil => rfl
  | cons field rest ih =>
    simp only [packRow,ih,packWord_spec,encodeRow,rowFields,List.map_cons,SourceRowTableProgram.encode,
      SourceRowTableProgram.bits,List.cons_append,List.length_cons,List.append_assoc]
    congr 1
    omega

def prepareInputs (left right : List Fraction) : Bits × ℕ :=
  let second := packRow [] right
  let first := packRow second.1 left
  (first.1,first.2+second.2+8)

def preparationBudget {R : Type*} [Semiring R] (count width : R) : R :=
  16*count*width+16*count+12

theorem prepareInputs_spec (left right : List Fraction) {count width : ℕ}
    (leftSize : left.length ≤ count) (rightSize : right.length ≤ count)
    (leftFits : ∀ x ∈ left, StoredBounded x width)
    (rightFits : ∀ x ∈ right, StoredBounded x width) :
    (prepareInputs left right).1 = encode left right ∧
      (prepareInputs left right).2 ≤ preparationBudget count width := by
  have leftBits := (row_bits left width leftFits).trans (Nat.mul_le_mul_right (2*width) leftSize)
  have rightBits := (row_bits right width rightFits).trans (Nat.mul_le_mul_right (2*width) rightSize)
  simp only [prepareInputs,packRow_spec,List.append_nil,encode]
  refine ⟨trivial,?_⟩
  calc
    _ ≤ 4*(count*(2*width))+4*(count*(2*width))+16*count+12 := by omega
    _ = _ := by unfold preparationBudget; ring

end DirectedFlowCutGap.InputRationalRowComparison
