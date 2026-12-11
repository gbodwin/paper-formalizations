import DirectedFlowCutGap.FramedBinaryOperands
import DirectedFlowCutGap.BinaryComparisonProgram
import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.AddressedWordOutput
import DirectedFlowCutGap.DirectNaturalView

/-! A single addressed program for one bisection decision. Read the two
endpoints once, emit the closed-interval flag, and on the open branch
emit the high bits of their sum. -/
namespace DirectedFlowCutGap.MachineBisectionStepProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open FramedBinaryOperands (input readerSteps)

def compareLabel (pc : Fin 48) : Fin 140 := ⟨pc.val,by omega⟩
def addLabel (pc : Fin 64) : Fin 140 := ⟨48+pc.val,by omega⟩
def firstLabel (pc : Fin 10) : Fin 140 := ⟨112+pc.val,by omega⟩
def secondLabel (pc : Fin 10) : Fin 140 := ⟨122+pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 140 := ⟨132+pc.val,by omega⟩

def program : Program 140 := fun pc =>
  if pc.val = 46 then .emit .r3 137
  else if pc.val = 111 then .branch .r3 138 (emitLabel 4) (emitLabel 4) 139
  else if pc.val = 120 then .move .r0 .r3 (secondLabel 9)
  else if pc.val = 130 then .move .r1 .r3 (compareLabel 30)
  else if pc.val = 137 then .branch .r3 (emitLabel 4) (addLabel 60) (emitLabel 4) (emitLabel 4)
  else if pc.val = 138 then .move .r0 .r3 (emitLabel 0)
  else if pc.val = 139 then .field .r0 .r3 true (emitLabel 0)
  else if bound : pc.val < 48 then
    ReferenceProgramLabels.instruction compareLabel (BinaryComparisonProgram.program ⟨pc.val,bound⟩)
  else if bound : pc.val < 112 then
    ReferenceProgramLabels.instruction addLabel (BinaryAdditionProgram.program ⟨pc.val-48,by omega⟩)
  else if bound : pc.val < 122 then
    ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program ⟨pc.val-112,by omega⟩)
  else if bound : pc.val < 132 then
    ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program ⟨pc.val-122,by omega⟩)
  else if bound : pc.val < 137 then
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-132,by omega⟩)
  else .halt

private theorem compare_slots (pc : Fin 48) (running : BinaryComparisonProgram.program pc ≠ .halt) :
    program (compareLabel pc) = ReferenceProgramLabels.instruction compareLabel (BinaryComparisonProgram.program pc) := by
  by_cases stopped : pc.val = 46
  · have equal : pc = 46 := Fin.ext stopped
    subst pc
    exact (running rfl).elim
  · simp [program,compareLabel,stopped,pc.isLt,show pc.val ≠ 111 by omega,show pc.val ≠ 120 by omega,
      show pc.val ≠ 130 by omega,show pc.val ≠ 137 by omega,show pc.val ≠ 138 by omega,show pc.val ≠ 139 by omega]

private theorem add_slots (pc : Fin 64) (running : BinaryAdditionProgram.program pc ≠ .halt) :
    program (addLabel pc) = ReferenceProgramLabels.instruction addLabel (BinaryAdditionProgram.program pc) := by
  by_cases stopped : pc.val = 63
  · have equal : pc = 63 := Fin.ext stopped
    subst pc
    exact (running rfl).elim
  · simp [program,addLabel,show 48+pc.val ≠ 46 by omega,show 48+pc.val ≠ 111 by omega,
      show 48+pc.val ≠ 120 by omega,show 48+pc.val ≠ 130 by omega,show 48+pc.val ≠ 137 by omega,
      show 48+pc.val ≠ 138 by omega,show 48+pc.val ≠ 139 by omega,show ¬48+pc.val<48 by omega,
      show 48+pc.val<112 by omega]

private theorem first_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (firstLabel pc) = ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,firstLabel,SelfDelimitedWordProgram.program]

private theorem second_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (secondLabel pc) = ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,secondLabel,SelfDelimitedWordProgram.program]

private theorem emit_slots (pc : Fin 5) (running : HeapWordEmit.program pc ≠ .halt) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  fin_cases pc <;> simp_all [program,emitLabel,HeapWordEmit.program]

def initial (source : Bits) : BitState 140 := FramedBinaryOperands.initial firstLabel source

def payload (upper lower : Bits) : Bits := (add false upper lower).1.tail

def output (upper lower : Bits) : Bits :=
  if (lessEqual upper lower).1 then [true] else false :: payload upper lower

def coreSteps (upper lower : Bits) : ℕ :=
  (BinaryComparisonProgram.steps upper lower+3)+2+
    if (lessEqual upper lower).1 then 0
    else (BinaryAdditionProgram.steps false upper lower+1)+2+(4*(payload upper lower).length+1)

def steps (upper lower : Bits) : ℕ := readerSteps upper lower+coreSteps upper lower

private theorem tail_run {heap : NaturalHeap} {d : ℕ} {word : Bits}
    (rep : BoolList heap d word) (next a b c : ℕ) (suffix : Bits) :
    ∃ root,
      NaturalRun program 2
        (FramedBinaryOperands.control heap next a b c d suffix (addLabel 63)) []
        (FramedBinaryOperands.control heap next root b c d suffix (emitLabel 0)) ∧
      BoolList heap root word.tail := by
  cases rep with
  | @nil _ found =>
    have branch : tickNatural program (FramedBinaryOperands.control heap next a b c d suffix (addLabel 63)) =
        some ⟨FramedBinaryOperands.control heap next a b c d suffix 138,[],0⟩ := by
      simp [tickNatural,show program (addLabel 63) = .branch .r3 138 (emitLabel 4) (emitLabel 4) 139 from rfl,
        FramedBinaryOperands.control,Registers.get,found,tagBranch]
    have nextPhase : tickNatural program (FramedBinaryOperands.control heap next a b c d suffix 138) =
        some ⟨FramedBinaryOperands.control heap next d b c d suffix (emitLabel 0),[],0⟩ := rfl
    exact ⟨d,NaturalRun.step branch (NaturalRun.step nextPhase (NaturalRun.done _)),BoolList.nil found⟩
  | @cons _ flag tail bit rest pair bool tailRep =>
    have branch : tickNatural program (FramedBinaryOperands.control heap next a b c d suffix (addLabel 63)) =
        some ⟨FramedBinaryOperands.control heap next a b c d suffix 139,[],0⟩ := by
      simp [tickNatural,show program (addLabel 63) = .branch .r3 138 (emitLabel 4) (emitLabel 4) 139 from rfl,
        FramedBinaryOperands.control,Registers.get,pair,tagBranch]
    have nextPhase : tickNatural program (FramedBinaryOperands.control heap next a b c d suffix 139) =
        some ⟨FramedBinaryOperands.control heap next tail b c d suffix (emitLabel 0),[],0⟩ := by
      simp [tickNatural,show program 139 = .field .r0 .r3 true (emitLabel 0) from rfl,
        FramedBinaryOperands.control,Registers.get,Registers.set,pair]
    exact ⟨tail,NaturalRun.step branch (NaturalRun.step nextPhase (NaturalRun.done _)),tailRep⟩

private theorem select_step {done : NaturalState 48} {closed : Bool}
    (atEnd : done.pc = 46) (stack : done.stack = [])
    (flag : done.heap[done.registers.d]? = some (.flag closed)) :
    NaturalRun program 2 (ReferenceProgramLabels.state compareLabel done) [.emit closed]
      (FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b done.registers.c
        done.registers.d done.source (if closed then emitLabel 4 else addLabel 60)) := by
  let middle := FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b
    done.registers.c done.registers.d done.source (137 : Fin 140)
  have there : (ReferenceProgramLabels.state compareLabel done).pc = compareLabel 46 :=
    congrArg compareLabel atEnd
  have tagged : tickNatural program (ReferenceProgramLabels.state compareLabel done) =
      some ⟨middle,[.emit closed],0⟩ := by
    unfold tickNatural
    rw [there,show program (compareLabel 46) = .emit .r3 137 from rfl]
    simp [middle,FramedBinaryOperands.control,ReferenceProgramLabels.state,Registers.get,stack,flag]
  have nextPhase : tickNatural program middle =
      some ⟨FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b done.registers.c
        done.registers.d done.source (if closed then emitLabel 4 else addLabel 60),[],0⟩ := by
    cases closed <;> simp [middle,FramedBinaryOperands.control,Registers.get,flag,tagBranch,tickNatural,
      show program 137 = .branch .r3 (emitLabel 4) (addLabel 60) (emitLabel 4) (emitLabel 4) from rfl]
  exact NaturalRun.step tagged (NaturalRun.step nextPhase (NaturalRun.done _))

private theorem add_and_emit {upper lower : Bits} {done : NaturalState 48}
    (dense : done.next = done.heap.length)
    (left : BoolList done.heap done.registers.a upper) (right : BoolList done.heap done.registers.b lower) :
    ∃ final, NaturalRun program ((BinaryAdditionProgram.steps false upper lower+1)+2+
      (4*(payload upper lower).length+1))
      (FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b done.registers.c
        done.registers.d done.source (addLabel 60)) ((payload upper lower).map Event.emit) final ∧
      final.pc = emitLabel 4 ∧ final.stack = [] ∧ final.source = done.source ∧
      BoolList final.heap final.registers.d (add false upper lower).1 ∧ final.next = final.heap.length ∧
      ∃ extra, final.heap = done.heap++extra ∧ extra.length = BinaryAdditionProgram.cells false upper lower := by
  let before := BinaryAdditionProgram.state done.heap done.next done.registers.a done.registers.b done.registers.c
    done.registers.d [] done.source 60
  obtain ⟨sum,run,rep,_,_,source,atEnd,stack,_,_,_,next,extended,_⟩ :=
    BinaryAdditionProgram.add_high false before rfl dense left right rfl
  have added : NaturalRun program (BinaryAdditionProgram.steps false upper lower+1)
      (FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b done.registers.c
        done.registers.d done.source (addLabel 60)) [] (ReferenceProgramLabels.state addLabel sum) := by
    simpa [before,FramedBinaryOperands.control,BinaryAdditionProgram.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run addLabel BinaryAdditionProgram.program program add_slots run
  obtain ⟨root,tail,represented⟩ := tail_run rep sum.next sum.registers.a sum.registers.b sum.registers.c sum.source
  have loaded : NaturalRun program 2 (ReferenceProgramLabels.state addLabel sum) []
      (FramedBinaryOperands.control sum.heap sum.next root sum.registers.b sum.registers.c sum.registers.d
        sum.source (emitLabel 0)) := by
    simpa [ReferenceProgramLabels.state,FramedBinaryOperands.control,stack,atEnd] using tail
  obtain ⟨last,flag,printed,_⟩ := HeapWordEmit.emit represented sum.next sum.registers.b sum.registers.c
    sum.registers.d [] sum.source
  let final := ReferenceProgramLabels.state emitLabel
    (HeapWordEmit.state sum.heap sum.next last sum.registers.b flag sum.registers.d [] sum.source 4)
  have emitted : NaturalRun program (4*(payload upper lower).length+1)
      (FramedBinaryOperands.control sum.heap sum.next root sum.registers.b sum.registers.c sum.registers.d
        sum.source (emitLabel 0)) ((payload upper lower).map Event.emit) final := by
    simpa [payload,final,FramedBinaryOperands.control,HeapWordEmit.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run emitLabel HeapWordEmit.program program emit_slots printed
  refine ⟨final,?_,rfl,rfl,source,rep,next,extended⟩
  simpa only [List.nil_append] using ConcreteExpressionProgram.append_run
    (ConcreteExpressionProgram.append_run added loaded) emitted

set_option maxRecDepth 4096 in
private theorem emit_halt : program (emitLabel 4) = .halt := by rfl

/-- The computed sum remains in the addressed heap at the last register.
A closed interval instead retains its Boolean tag. This interface permits
a caller to reuse the midpoint by address after emitting the word. -/
theorem calculate_high {heap : NaturalHeap} {next lhs rhs c d : ℕ} {upper lower suffix : Bits}
    (dense : next = heap.length) (leftWord : BoolList heap lhs upper) (rightWord : BoolList heap rhs lower) :
    ∃ final, NaturalRun program (coreSteps upper lower)
      (FramedBinaryOperands.control heap next lhs rhs c d suffix (compareLabel 30))
      ((output upper lower).map Event.emit) final ∧ final.pc = emitLabel 4 ∧ final.stack = [] ∧
      final.source = suffix ∧ final.next = final.heap.length ∧
      (∃ extra, final.heap = heap++extra ∧ extra.length ≤ BinaryComparisonProgram.cells upper lower+1+
        BinaryAdditionProgram.cells false upper lower) ∧
      if (lessEqual upper lower).1 then final.heap[final.registers.d]? = some (.flag true)
      else BoolList final.heap final.registers.d (add false upper lower).1 := by
  let before := BinaryComparisonProgram.state heap next lhs rhs c d [] suffix 30
  obtain ⟨done,comparison,flag,leftRep,rightRep,lAddr,rAddr,_,stack,tape,atEnd,nextAddr,extended,_⟩ :=
    BinaryComparisonProgram.compare_high before rfl dense leftWord rightWord rfl
  have compared : NaturalRun program (BinaryComparisonProgram.steps upper lower+3)
      (FramedBinaryOperands.control heap next lhs rhs c d suffix (compareLabel 30)) []
      (ReferenceProgramLabels.state compareLabel done) := by
    simpa [before,FramedBinaryOperands.control,BinaryComparisonProgram.state,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run compareLabel BinaryComparisonProgram.program program compare_slots comparison
  have selected := select_step atEnd stack flag
  cases closed : (lessEqual upper lower).1 with
  | true =>
    let out := FramedBinaryOperands.control done.heap done.next done.registers.a done.registers.b
      done.registers.c done.registers.d done.source (emitLabel 4)
    refine ⟨out,?_,rfl,rfl,tape,nextAddr,?_,?_⟩
    · simpa [coreSteps,output,closed,out,Nat.add_assoc] using
        ConcreteExpressionProgram.append_run compared selected
    · obtain ⟨extra,heapEq,count⟩ := extended
      exact ⟨extra,heapEq,count.le.trans (Nat.le_add_right _ _)⟩
    · simpa only [closed,ite_true,out,FramedBinaryOperands.control] using flag
  | false =>
    have left : BoolList done.heap done.registers.a upper := by rw [lAddr]; exact leftRep
    have right : BoolList done.heap done.registers.b lower := by rw [rAddr]; exact rightRep
    obtain ⟨out,emitted,atExit,noFrames,retained,sum,newNext,addedHeap⟩ := add_and_emit nextAddr left right
    have tagged := ConcreteExpressionProgram.append_run
      (by simpa only [closed,ite_false,Bool.false_eq_true] using selected) emitted
    refine ⟨out,?_,atExit,noFrames,retained.trans tape,newNext,?_,?_⟩
    · have count : coreSteps upper lower =
          (BinaryComparisonProgram.steps upper lower+3)+
            (2+((BinaryAdditionProgram.steps false upper lower+1)+2+(4*(payload upper lower).length+1))) := by
        simp only [coreSteps,closed,Bool.false_eq_true,ite_false]
        omega
      rw [count]
      simpa only [output,closed,Bool.false_eq_true,ite_false,List.map_cons,List.nil_append,List.cons_append] using
        ConcreteExpressionProgram.append_run compared tagged
    · obtain ⟨extra,heapEq,count⟩ := extended
      obtain ⟨more,allEq,added⟩ := addedHeap
      refine ⟨extra++more,?_,?_⟩
      · simpa only [heapEq,before,BinaryComparisonProgram.state,List.append_assoc] using allEq
      · rw [List.length_append,count,added]
    · simpa only [closed,Bool.false_eq_true,ite_false] using sum

theorem compute_bit (upper lower suffix : Bits) :
    ∃ charge out, Run program (steps upper lower) charge (initial (input upper lower++suffix))
      ((input upper lower).map Event.request++(output upper lower).map Event.emit) out ∧
      out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧ (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 140 1 0 (steps upper lower) := by
  obtain ⟨heap,lhs,rhs,read,leftWord,rightWord,dense⟩ :=
    FramedBinaryOperands.read program firstLabel secondLabel (compareLabel 30) first_slots second_slots
      rfl rfl upper lower suffix
  obtain ⟨final,calculated,endAt,empty,remaining,_,_,_⟩ := calculate_high dense leftWord rightWord (c := 0) (d := rhs)
    (suffix := suffix)
  have whole : NaturalRun program (steps upper lower) (eraseState (initial (input upper lower++suffix)))
      ((input upper lower).map Event.request++(output upper lower).map Event.emit) final := by
    exact ConcreteExpressionProgram.append_run read calculated
  have stop : tickNatural program final = none := by
    unfold tickNatural
    rw [endAt,emit_halt]
  have bounded : (initial (input upper lower++suffix)).Bounded 1 0 := by
    simp [initial,FramedBinaryOperands.initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded whole stop
  refine ⟨charge,out,run,source.trans remaining,?_,(congrArg State.pc erased).trans endAt,halt,paid⟩
  have frames : (eraseState out).stack = [] := (congrArg State.stack erased).trans empty
  simpa [eraseState,State.map] using frames

theorem output_length (upper lower : Bits) : (output upper lower).length ≤ upper.length+lower.length+2 := by
  have fit := MachineNaturalSum.output_length upper lower
  unfold output
  split
  · simp
  · simp only [payload,List.length_cons,List.length_tail]
    omega

private theorem compare_steps_le (upper lower : Bits) :
    BinaryComparisonProgram.steps upper lower ≤ 8*(upper.length+lower.length)+11 := by
  induction upper generalizing lower with
  | nil =>
    have fee := BinaryZeroProgram.steps_bound lower
    simp only [BinaryComparisonProgram.steps,List.length_nil,zero_add]
    omega
  | cons bit more ih =>
    cases lower with
    | nil =>
      have fee := BinaryZeroProgram.steps_bound (bit :: more)
      simp only [BinaryComparisonProgram.steps,List.length_nil,add_zero]
      omega
    | cons other rest =>
      have recursed := ih rest
      have finish : BinaryComparisonProgram.finishSteps (BinaryComparisonProgram.order more rest) ≤ 7 := by
        unfold BinaryComparisonProgram.finishSteps
        split <;> omega
      simp only [BinaryComparisonProgram.steps,List.length_cons]
      omega

def fuel (width : ℕ) : ℕ := 32*width+44

theorem steps_le (upper lower : Bits) : steps upper lower ≤ fuel (upper.length+lower.length) := by
  have comparison := compare_steps_le upper lower
  have addition := BinaryAdditionProgram.steps_bound false upper lower
  have tailFit : (payload upper lower).length ≤ upper.length+lower.length := by
    have sum := MachineNaturalSum.output_length upper lower
    unfold payload
    rw [List.length_tail]
    omega
  unfold fuel steps coreSteps readerSteps
  split <;> omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def observationBudget (width : ℕ) : ℕ := AddressedWordOutput.budget 140 (fuel width) (2*width+2) (width+2)

theorem observe_spec (upper lower suffix : Bits) :
    let result := observe (input upper lower++suffix) (fuel (upper.length+lower.length))
    result.1 = some (output upper lower,suffix) ∧ result.2 ≤ observationBudget (upper.length+lower.length) := by
  obtain ⟨_,_,run,source,_,atEnd,stopped,paid⟩ := compute_bit upper lower suffix
  have encoded : (input upper lower).length ≤ 2*(upper.length+lower.length)+2 := by
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  exact AddressedWordOutput.observe_spec run stopped atEnd source paid (steps_le upper lower) encoded
    (output_length upper lower)

private def readOutput (seen : PhysicalCoverAccess.Read (Bits × Bits)) : Option ℕ × ℕ :=
  match seen.1 with
  | some (.false :: word,_) =>
    let decoded := DirectNaturalView.decode word
    (some decoded.1,seen.2+decoded.2+4)
  | _ => (none,seen.2+4)

def run (lo hi : ℕ) : Option ℕ × ℕ :=
  let upper := DirectNaturalView.encode hi
  let lower := DirectNaturalView.encode lo
  let source := input upper.1 lower.1
  let output := readOutput (observe source (fuel (upper.1.length+lower.1.length)))
  (output.1,upper.2+lower.2+8*(source.length+1)+output.2)

private theorem payload_value (upper lower : Bits) :
    value (payload upper lower) = (value upper+value lower)/2 := by
  have sum := (add_spec false upper lower).1
  simp only [Bool.toNat_false,add_zero] at sum
  rw [← sum]
  unfold payload
  cases word : (add false upper lower).1 with
  | nil => rfl
  | cons bit rest =>
    simp only [List.tail_cons,value]
    have small : bit.toNat ≤ 1 := by cases bit <;> decide
    omega

set_option maxRecDepth 4096 in
theorem run_value (lo hi : ℕ) : (run lo hi).1 = if lo<hi then some (lo+(hi-lo)/2) else none := by
  let upper := DirectNaturalView.encode hi
  let lower := DirectNaturalView.encode lo
  have high : value upper.1 = hi := by simp only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have low : value lower.1 = lo := by simp only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have comparison : (lessEqual upper.1 lower.1).1 = true ↔ hi ≤ lo := by
    rw [(lessEqual_spec ..).1,high,low]
  have seen := (observe_spec upper.1 lower.1 []).1
  rw [List.append_nil] at seen
  dsimp only [run]
  dsimp only [upper,lower] at seen
  by_cases openInterval : lo<hi
  · have flag : (lessEqual upper.1 lower.1).1 ≠ true := fun h => openInterval.not_ge (comparison.mp h)
    dsimp only [upper,lower] at flag high low
    simp only [readOutput,seen,output,flag,Bool.false_eq_true,ite_false,openInterval,ite_true,DirectNaturalView.decode_eq,
      BinaryNaturalView.decode_value,payload_value,high,low,Option.some.injEq]
    omega
  · have flag := comparison.mpr (Nat.le_of_not_gt openInterval)
    dsimp only [upper,lower] at flag
    simp only [readOutput,seen,output,flag,ite_true,openInterval,ite_false]

def budget (width : ℕ) : ℕ :=
  32*(width+1)^2+8*(4*width+3)+observationBudget (2*width)+16*(2*width+2)^2+4

private theorem observationBudget_mono {small large : ℕ} (fit : small ≤ large) :
    observationBudget small ≤ observationBudget large := by
  unfold observationBudget AddressedWordOutput.budget fuel
  gcongr

theorem budget_mono {small large : ℕ} (fit : small ≤ large) : budget small ≤ budget large := by
  have twice := observationBudget_mono (Nat.mul_le_mul_left 2 fit)
  unfold budget
  gcongr

theorem run_paid {lo hi width : ℕ} (lowFit : lo.size ≤ width) (highFit : hi.size ≤ width) :
    (run lo hi).2 ≤ budget width := by
  let upper := DirectNaturalView.encode hi
  let lower := DirectNaturalView.encode lo
  have high : upper.1.length ≤ width := by
    simpa only [upper,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using highFit
  have low : lower.1.length ≤ width := by
    simpa only [lower,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using lowFit
  have encode_paid (value : ℕ) (fit : value.size ≤ width) :
      (DirectNaturalView.encode value).2 ≤ 16*(width+1)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid value).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) 2))
  have upperPaid := encode_paid hi highFit
  have lowerPaid := encode_paid lo lowFit
  let size := upper.1.length+lower.1.length
  let source := input upper.1 lower.1
  let seen := observe source (fuel size)
  have framed : 8*(source.length+1) ≤ 8*(4*width+3) := by
    dsimp only [source]
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  obtain ⟨exactWord,paid⟩ := observe_spec upper.1 lower.1 []
  rw [List.append_nil] at exactWord paid
  change seen.1 = _ at exactWord
  have runFee : seen.2 ≤ observationBudget (2*width) :=
    paid.trans (observationBudget_mono (by omega))
  have tailFit : (payload upper.1 lower.1).length ≤ 2*width+1 := by
    have sum := MachineNaturalSum.output_length upper.1 lower.1
    unfold payload
    rw [List.length_tail]
    omega
  have decoded : (DirectNaturalView.decode (payload upper.1 lower.1)).2 ≤ 16*(2*width+2)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  change upper.2+lower.2+8*(source.length+1)+(readOutput seen).2 ≤ _
  unfold budget
  by_cases closed : (lessEqual upper.1 lower.1).1 = true
  · simp only [readOutput,exactWord,output,closed,ite_true]
    dsimp only [upper,lower] at *
    omega
  · simp only [readOutput,exactWord,output,closed,Bool.false_eq_true,ite_false]
    dsimp only [upper,lower] at *
    omega

end DirectedFlowCutGap.MachineBisectionStepProgram
