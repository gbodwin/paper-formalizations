import DirectedFlowCutGap.MachineBisectionStepProgram
import DirectedFlowCutGap.ReferenceProgramStack
import DirectedFlowCutGap.ReusableAddressedHeap

/-! Retain endpoint addresses in a single machine. The midpoint phase
emits an oracle query and pauses at an explicit input instruction. A
supplied answer updates one endpoint without reframing either endpoint. -/
namespace DirectedFlowCutGap.AddressedBisectionService

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PackedBooleanConstructor (boolList_extend)
open ReusableAddressedHeap (Fits)

def stepLabel (pc : Fin 140) : Fin 187 := ⟨pc.val,by omega⟩
def incrementLabel (pc : Fin 16) : Fin 187 := ⟨151+pc.val,by omega⟩
def highLabel (pc : Fin 10) : Fin 187 := ⟨167+pc.val,by omega⟩
def lowLabel (pc : Fin 10) : Fin 187 := ⟨177+pc.val,by omega⟩

/-- A saved caller retains both old endpoints while the existing
midpoint program emits the reply and returns its sum reference in r3. -/
def program : Program 187 := fun pc =>
  if pc.val = 136 then .ret .r3
  else if pc.val = 140 then .call (stepLabel (MachineBisectionStepProgram.compareLabel 30)) 141 .r3
  else if pc.val = 141 then .branch .r3 142 146 146 143
  else if pc.val = 142 then .move .r2 .r3 144
  else if pc.val = 143 then .field .r2 .r3 true 144
  else if pc.val = 144 then .request .r3 145
  else if pc.val = 145 then .branch .r3 146 149 147 146
  else if pc.val = 146 then .halt
  else if pc.val = 147 then .move .r0 .r2 140
  else if pc.val = 148 then .move .r3 .r3 140
  else if pc.val = 149 then .call 150 148 .r1
  else if pc.val = 150 then .move .r0 .r2 (incrementLabel 15)
  else if pc.val = 165 then .ret .r3
  else if pc.val = 175 then .move .r0 .r3 (lowLabel 9)
  else if pc.val = 185 then .move .r1 .r3 140
  else if bound : pc.val < 140 then
    ReferenceProgramLabels.instruction stepLabel (MachineBisectionStepProgram.program ⟨pc.val,bound⟩)
  else if bound : pc.val < 167 then
    ReferenceProgramLabels.instruction incrementLabel (BinaryIncrementProgram.program ⟨pc.val-151,by omega⟩)
  else if bound : pc.val < 177 then
    ReferenceProgramLabels.instruction highLabel (SelfDelimitedWordProgram.program ⟨pc.val-167,by omega⟩)
  else
    ReferenceProgramLabels.instruction lowLabel (SelfDelimitedWordProgram.program ⟨pc.val-177,by omega⟩)

/-- Stop at the answer boundary before the request instruction. The
reference request instruction itself supplies false if its tape is empty. -/
def queryProgram : Program 187 := fun pc => if pc.val = 144 then .halt else program pc

/-- Stop once the endpoint words are ready for the next midpoint. -/
def resumeProgram : Program 187 := fun pc => if pc.val = 140 then .halt else program pc

set_option maxRecDepth 4096 in
private theorem step_slots (pc : Fin 140) (running : MachineBisectionStepProgram.program pc ≠ .halt) :
    queryProgram (stepLabel pc) = ReferenceProgramLabels.instruction stepLabel (MachineBisectionStepProgram.program pc) := by
  by_cases returns : pc.val = 136
  · have eq : pc = MachineBisectionStepProgram.emitLabel 4 := Fin.ext returns
    subst pc
    exact (running rfl).elim
  · have below := pc.isLt
    simp [queryProgram,program,stepLabel,returns,below,show pc.val ≠ 140 by omega,show pc.val ≠ 141 by omega,
      show pc.val ≠ 142 by omega,show pc.val ≠ 143 by omega,show pc.val ≠ 144 by omega,show pc.val ≠ 145 by omega,
      show pc.val ≠ 146 by omega,
      show pc.val ≠ 147 by omega,show pc.val ≠ 148 by omega,show pc.val ≠ 149 by omega,show pc.val ≠ 150 by omega,
      show pc.val ≠ 165 by omega,show pc.val ≠ 175 by omega,show pc.val ≠ 185 by omega]

private theorem increment_slots (pc : Fin 16) (running : BinaryIncrementProgram.program pc ≠ .halt) :
    resumeProgram (incrementLabel pc) = ReferenceProgramLabels.instruction incrementLabel (BinaryIncrementProgram.program pc) := by
  fin_cases pc <;> simp_all [resumeProgram,program,incrementLabel,BinaryIncrementProgram.program]

private theorem high_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    resumeProgram (highLabel pc) = ReferenceProgramLabels.instruction highLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [resumeProgram,program,highLabel,SelfDelimitedWordProgram.program]

private theorem low_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    resumeProgram (lowLabel pc) = ReferenceProgramLabels.instruction lowLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [resumeProgram,program,lowLabel,SelfDelimitedWordProgram.program]

def initial (source : Bits) : BitState 187 := FramedBinaryOperands.initial highLabel source

private abbrev control := @FramedBinaryOperands.control 187

structure Endpoints (s : NaturalState 187) (upper lower : Bits) : Prop where
  high : BoolList s.heap s.registers.a upper
  low : BoolList s.heap s.registers.b lower
  dense : s.next = s.heap.length
  stack : s.stack = []

theorem prepare_high (upper lower suffix : Bits) :
    ∃ atEntry, NaturalRun resumeProgram (FramedBinaryOperands.readerSteps upper lower)
      (eraseState (initial (FramedBinaryOperands.input upper lower++suffix)))
      ((FramedBinaryOperands.input upper lower).map Event.request) atEntry ∧
      Endpoints atEntry upper lower ∧ atEntry.pc = 140 ∧ atEntry.source = suffix := by
  obtain ⟨heap,a,b,read,high,low,dense⟩ := FramedBinaryOperands.read resumeProgram highLabel lowLabel 140
    high_slots low_slots rfl rfl upper lower suffix
  exact ⟨_,read,⟨high,low,dense,rfl⟩,rfl,rfl⟩

private theorem open_readback {heap : NaturalHeap} {d : ℕ} {word : Bits}
    (represented : BoolList heap d word) (next a b c : ℕ) (suffix : Bits) :
    ∃ root, NaturalRun queryProgram 2 (control heap next a b c d suffix 141) []
      (control heap next a b root d suffix 144) ∧ BoolList heap root word.tail := by
  cases represented with
  | @nil _ found =>
    have branch : tickNatural queryProgram (control heap next a b c d suffix 141) =
        some ⟨control heap next a b c d suffix 142,[],0⟩ := by
      simp [tickNatural,show queryProgram 141 = .branch .r3 142 146 146 143 from rfl,control,
        FramedBinaryOperands.control,Registers.get,found,tagBranch]
    have save : tickNatural queryProgram (control heap next a b c d suffix 142) =
        some ⟨control heap next a b d d suffix 144,[],0⟩ := rfl
    exact ⟨d,NaturalRun.step branch (NaturalRun.step save (NaturalRun.done _)),BoolList.nil found⟩
  | @cons _ flag tail bit rest pair bool tailRep =>
    have branch : tickNatural queryProgram (control heap next a b c d suffix 141) =
        some ⟨control heap next a b c d suffix 143,[],0⟩ := by
      simp [tickNatural,show queryProgram 141 = .branch .r3 142 146 146 143 from rfl,control,
        FramedBinaryOperands.control,Registers.get,pair,tagBranch]
    have save : tickNatural queryProgram (control heap next a b c d suffix 143) =
        some ⟨control heap next a b tail d suffix 144,[],0⟩ := by
      simp [tickNatural,show queryProgram 143 = .field .r2 .r3 true 144 from rfl,control,
        FramedBinaryOperands.control,Registers.get,Registers.set,pair]
    exact ⟨tail,NaturalRun.step branch (NaturalRun.step save (NaturalRun.done _)),tailRep⟩

def querySteps (upper lower : Bits) : ℕ :=
  (1+MachineBisectionStepProgram.coreSteps upper lower)+1+
    if (lessEqual upper lower).1 then 1 else 2

set_option maxRecDepth 4096 in
theorem query_high {heap : NaturalHeap} {next a b c d : ℕ} {upper lower suffix : Bits}
    (dense : next = heap.length) (high : BoolList heap a upper) (low : BoolList heap b lower) :
    ∃ out, NaturalRun queryProgram (querySteps upper lower) (control heap next a b c d suffix 140)
      ((MachineBisectionStepProgram.output upper lower).map Event.emit) out ∧
      Endpoints out upper lower ∧ out.source = suffix ∧
      (∃ more, out.heap = heap++more ∧ more.length ≤ BinaryComparisonProgram.cells upper lower+1+
        BinaryAdditionProgram.cells false upper lower) ∧
      if (lessEqual upper lower).1 then out.pc = 146
      else out.pc = 144 ∧ BoolList out.heap out.registers.c (MachineBisectionStepProgram.payload upper lower) := by
  obtain ⟨final,calculated,atExit,noFrames,source,newNext,⟨extra,extended,count⟩,result⟩ :=
    MachineBisectionStepProgram.calculate_high dense high low (c := c) (d := d) (suffix := suffix)
  let frame : Frame ℕ 187 := ⟨141,.r3,⟨a,b,c,d⟩⟩
  let entry := control heap next a b c d suffix (stepLabel (MachineBisectionStepProgram.compareLabel 30))
  let after := ReferenceProgramLabels.state stepLabel final
  have inner : NaturalRun queryProgram (MachineBisectionStepProgram.coreSteps upper lower) entry
      ((MachineBisectionStepProgram.output upper lower).map Event.emit) after := by
    simpa [entry,after,ReferenceProgramLabels.state,FramedBinaryOperands.control] using
      ReferenceProgramLabels.run stepLabel MachineBisectionStepProgram.program queryProgram step_slots calculated
  have call : tickNatural queryProgram (control heap next a b c d suffix 140) =
      some ⟨ReferenceProgramStack.state [frame] entry,[],0⟩ := rfl
  have entered := NaturalRun.step call (ReferenceProgramStack.run queryProgram [frame] inner)
  let restored := control final.heap final.next a b c final.registers.d suffix 141
  have back : tickNatural queryProgram (ReferenceProgramStack.state [frame] after) = some ⟨restored,[],0⟩ := by
    unfold tickNatural
    rw [show (ReferenceProgramStack.state [frame] after).pc =
      stepLabel (MachineBisectionStepProgram.emitLabel 4) from congrArg stepLabel atExit,
      show queryProgram (stepLabel (MachineBisectionStepProgram.emitLabel 4)) = .ret .r3 from rfl]
    simp [ReferenceProgramStack.state,ReferenceProgramLabels.state,after,frame,restored,
      FramedBinaryOperands.control,noFrames,source,Registers.get,Registers.set]
  have finished : NaturalRun queryProgram ((1+MachineBisectionStepProgram.coreSteps upper lower)+1)
      (control heap next a b c d suffix 140) ((MachineBisectionStepProgram.output upper lower).map Event.emit) restored := by
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ConcreteExpressionProgram.append_run entered (NaturalRun.step back (NaturalRun.done _))
  have highRetained : BoolList final.heap a upper := by rw [extended]; exact boolList_extend high extra
  have lowRetained : BoolList final.heap b lower := by rw [extended]; exact boolList_extend low extra
  cases closed : (lessEqual upper lower).1 with
  | false =>
    have words : BoolList final.heap final.registers.d (add false upper lower).1 := by
      simpa only [closed,Bool.false_eq_true,ite_false] using result
    obtain ⟨root,readback,mid⟩ := open_readback words final.next a b c suffix
    let out := control final.heap final.next a b root final.registers.d suffix 144
    refine ⟨out,?_,⟨highRetained,lowRetained,newNext,rfl⟩,rfl,⟨extra,extended,count⟩,?_⟩
    · simpa only [querySteps,closed,Bool.false_eq_true,ite_false,List.append_nil] using
        ConcreteExpressionProgram.append_run finished readback
    · exact ⟨rfl,mid⟩
  | true =>
    let stop := control final.heap final.next a b c final.registers.d suffix 146
    have flag : final.heap[final.registers.d]? = some (.flag true) := by
      simpa only [closed,ite_true] using result
    have branch : tickNatural queryProgram restored = some ⟨stop,[],0⟩ := by
      simp [restored,stop,tickNatural,show queryProgram 141 = .branch .r3 142 146 146 143 from rfl,
        FramedBinaryOperands.control,Registers.get,flag,tagBranch]
    refine ⟨stop,?_,⟨highRetained,lowRetained,newNext,rfl⟩,rfl,⟨extra,extended,count⟩,rfl⟩
    simpa only [querySteps,closed,ite_true,List.append_nil] using
      ConcreteExpressionProgram.append_run finished (NaturalRun.step branch (NaturalRun.done _))

set_option maxRecDepth 4096 in
private theorem rejected_high {heap : NaturalHeap} {next a b c d : ℕ} {word suffix : Bits}
    (dense : next = heap.length) (middle : BoolList heap c word) :
    ∃ out, NaturalRun resumeProgram (2+(BinaryIncrementProgram.steps word+1)+2)
      (control heap next a b c d suffix 149) [] out ∧ out.pc = 140 ∧ out.stack = [] ∧
      out.source = suffix ∧ out.next = out.heap.length ∧ out.registers.a = a ∧
      BoolList out.heap out.registers.b (increment true word).1 ∧
      ∃ more, out.heap = heap++more ∧ more.length = BinaryIncrementProgram.cells word := by
  let before := BinaryIncrementProgram.state heap next c b c d [] suffix 15
  obtain ⟨done,incremented,result,_,tape,atExit,noFrames,_,_,_,newNext,extended,_⟩ :=
    BinaryIncrementProgram.increment_high before rfl dense middle rfl
  let frame : Frame ℕ 187 := ⟨148,.r1,⟨a,b,c,d⟩⟩
  let opened := control heap next a b c d suffix 150
  let entry := control heap next c b c d suffix (incrementLabel 15)
  let last := ReferenceProgramLabels.state incrementLabel done
  have called : tickNatural resumeProgram (control heap next a b c d suffix 149) =
      some ⟨ReferenceProgramStack.state [frame] opened,[],0⟩ := rfl
  have configured : tickNatural resumeProgram (ReferenceProgramStack.state [frame] opened) =
      some ⟨ReferenceProgramStack.state [frame] entry,[],0⟩ := rfl
  have inner : NaturalRun resumeProgram (BinaryIncrementProgram.steps word+1) entry [] last := by
    simpa [before,entry,last,BinaryIncrementProgram.state,FramedBinaryOperands.control,ReferenceProgramLabels.state] using
      ReferenceProgramLabels.run incrementLabel BinaryIncrementProgram.program resumeProgram increment_slots incremented
  let restored := control done.heap done.next a done.registers.d c d suffix 148
  let out := control done.heap done.next a done.registers.d c d suffix 140
  have returned : tickNatural resumeProgram (ReferenceProgramStack.state [frame] last) = some ⟨restored,[],0⟩ := by
    unfold tickNatural
    rw [show (ReferenceProgramStack.state [frame] last).pc = incrementLabel 14 from congrArg incrementLabel atExit,
      show resumeProgram (incrementLabel 14) = .ret .r3 from rfl]
    simp [ReferenceProgramStack.state,ReferenceProgramLabels.state,last,frame,restored,
      FramedBinaryOperands.control,noFrames,tape,before,BinaryIncrementProgram.state,Registers.get,Registers.set]
  have ready : tickNatural resumeProgram restored = some ⟨out,[],0⟩ := rfl
  refine ⟨out,?_,rfl,rfl,rfl,newNext,rfl,result,extended⟩
  have beforeRun := NaturalRun.step called (NaturalRun.step configured
    (NaturalRun.done (ReferenceProgramStack.state [frame] entry)))
  have afterRun := NaturalRun.step returned (NaturalRun.step ready (NaturalRun.done out))
  exact ConcreteExpressionProgram.append_run
    (ConcreteExpressionProgram.append_run beforeRun (ReferenceProgramStack.run resumeProgram [frame] inner)) afterRun

def resumeSteps (word : Bits) (accept : Bool) : ℕ :=
  2+if accept then 1 else 2+(BinaryIncrementProgram.steps word+1)+2

set_option maxRecDepth 4096 in
/-- Supply one explicit oracle answer and consume only that bit. The
next interval keeps the prior heap and both updated endpoint references. -/
theorem resume_high {heap : NaturalHeap} {next a b c d : ℕ} {upper lower word suffix : Bits}
    (dense : next = heap.length) (high : BoolList heap a upper) (low : BoolList heap b lower)
    (middle : BoolList heap c word) (accept : Bool) :
    ∃ out, NaturalRun resumeProgram (resumeSteps word accept) (control heap next a b c d (accept::suffix) 144)
      [.request accept] out ∧ Endpoints out (if accept then word else upper)
        (if accept then lower else (increment true word).1) ∧ out.pc = 140 ∧ out.source = suffix ∧
      ∃ more, out.heap = heap++more ∧ more.length = if accept then 1 else 1+BinaryIncrementProgram.cells word := by
  let extended := heap++[Cell.flag accept]
  have bound : next+1 = extended.length := by simp [extended,dense]
  have flag : extended[next]? = some (.flag accept) := by simp [extended,dense]
  let supplied := control extended (next+1) a b c next suffix 145
  have request : tickNatural resumeProgram (control heap next a b c d (accept::suffix) 144) =
      some ⟨supplied,[.request accept],0⟩ := rfl
  have selected : tickNatural resumeProgram supplied =
      some ⟨control extended (next+1) a b c next suffix (if accept then 147 else 149),[],0⟩ := by
    cases accept <;> simp [supplied,tickNatural,show resumeProgram 145 = .branch .r3 146 149 147 146 from rfl,
      FramedBinaryOperands.control,Registers.get,flag,tagBranch]
  cases accept with
  | true =>
    let out := control extended (next+1) c b c next suffix 140
    have update : tickNatural resumeProgram (control extended (next+1) a b c next suffix 147) =
        some ⟨out,[],0⟩ := rfl
    refine ⟨out,?_,?_,rfl,rfl,⟨[.flag true],rfl,rfl⟩⟩
    · exact NaturalRun.step request (NaturalRun.step selected (NaturalRun.step update (NaturalRun.done _)))
    · exact ⟨boolList_extend middle _,boolList_extend low _,bound,rfl⟩
  | false =>
    have mid : BoolList extended c word := boolList_extend middle _
    obtain ⟨out,advanced,atEntry,noFrames,tape,newNext,upperRef,newLow,⟨extra,extent,count⟩⟩ :=
      rejected_high bound mid (a := a) (b := b) (d := next) (suffix := suffix)
    refine ⟨out,?_,?_,atEntry,tape,⟨.flag false :: extra,?_,?_⟩⟩
    · have incoming := NaturalRun.step request (NaturalRun.step selected (NaturalRun.done _))
      simpa [resumeSteps,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ConcreteExpressionProgram.append_run incoming advanced
    · have highRetained : BoolList out.heap out.registers.a upper := by
        rw [upperRef,extent]
        exact boolList_extend (boolList_extend high _) _
      exact ⟨highRetained,newLow,newNext,noFrames⟩
    · simpa [extended,List.append_assoc] using extent
    · simp [count,Nat.add_comm]

private theorem control_eta (s : NaturalState 187) (stack : s.stack = []) {pc : Fin 187} (atEntry : s.pc = pc) :
    s = control s.heap s.next s.registers.a s.registers.b s.registers.c s.registers.d s.source pc := by
  cases s with
  | mk heap next registers saved label source =>
    cases registers
    simp_all [FramedBinaryOperands.control]

private theorem resume_stop {s : NaturalState 187} (atEntry : s.pc = 140) : tickNatural resumeProgram s = none := by
  unfold tickNatural
  rw [atEntry,show resumeProgram 140 = .halt from rfl]

private theorem query_stop {s : NaturalState 187} (boundary : s.pc = 144 ∨ s.pc = 146) :
    tickNatural queryProgram s = none := by
  unfold tickNatural
  rcases boundary with waiting | closed
  · rw [waiting,show queryProgram 144 = .halt from rfl]
  · rw [closed,show queryProgram 146 = .halt from rfl]

theorem prepare_bit (upper lower suffix : Bits) :
    ∃ pay out, Run resumeProgram (FramedBinaryOperands.readerSteps upper lower) pay
      (initial (FramedBinaryOperands.input upper lower++suffix))
      ((FramedBinaryOperands.input upper lower).map Event.request) out ∧
      Endpoints (eraseState out) upper lower ∧ out.pc = 140 ∧ out.source = suffix ∧ Fits out ∧
      (attempt resumeProgram out).result = none ∧
      pay+(attempt resumeProgram out).operations ≤ completeBound 187 1 0 (FramedBinaryOperands.readerSteps upper lower) := by
  obtain ⟨final,read,represented,atEntry,remaining⟩ := prepare_high upper lower suffix
  let before := initial (FramedBinaryOperands.input upper lower++suffix)
  have fit : Fits before := by
    simp [before,initial,FramedBinaryOperands.initial,Fits,value,State.Bounded,State.records,Registers.All,Heap.Bounded]
  have bounded : before.Bounded 1 0 := fit.2
  obtain ⟨pay,out,run,erased,terminal,fee,tape⟩ := terminating_simulation bounded read (resume_stop atEntry)
  refine ⟨pay,out,run,?_,(congrArg State.pc erased).trans atEntry,tape.trans remaining,
    ReusableAddressedHeap.run run fit,terminal,fee⟩
  simpa only [erased] using represented

theorem query_bit {before : BitState 187} {upper lower : Bits}
    (fit : Fits before) (represented : Endpoints (eraseState before) upper lower) (atEntry : before.pc = 140) :
    ∃ pay out, Run queryProgram (querySteps upper lower) pay before
      ((MachineBisectionStepProgram.output upper lower).map Event.emit) out ∧
      Endpoints (eraseState out) upper lower ∧ out.source = before.source ∧ Fits out ∧
      (attempt queryProgram out).result = none ∧
      pay+(attempt queryProgram out).operations ≤ completeBound 187 before.records before.heap.length (querySteps upper lower) ∧
      (∃ more, (eraseState out).heap = (eraseState before).heap++more ∧ more.length ≤
        BinaryComparisonProgram.cells upper lower+1+BinaryAdditionProgram.cells false upper lower) ∧
      if (lessEqual upper lower).1 then out.pc = 146
      else out.pc = 144 ∧ BoolList (eraseState out).heap (eraseState out).registers.c
        (MachineBisectionStepProgram.payload upper lower) := by
  let s := eraseState before
  obtain ⟨final,calculated,words,source,added,status⟩ :=
    query_high represented.dense represented.high represented.low (c := s.registers.c) (d := s.registers.d)
      (suffix := s.source)
  have start := control_eta s represented.stack (pc := 140) atEntry
  rw [← start] at calculated
  have boundary : final.pc = 144 ∨ final.pc = 146 := by
    cases closed : (lessEqual upper lower).1 with
    | false =>
      simp only [closed,Bool.false_eq_true,ite_false] at status
      exact Or.inl status.1
    | true =>
      simp only [closed,ite_true] at status
      exact Or.inr status
  obtain ⟨pay,out,run,erased,terminal,fee,tape⟩ :=
    terminating_simulation fit.2 calculated (query_stop boundary)
  have pc : out.pc = final.pc := congrArg State.pc erased
  refine ⟨pay,out,run,?_,tape.trans source,ReusableAddressedHeap.run run fit,terminal,fee,?_,?_⟩
  · simpa only [erased] using words
  · simpa only [erased] using added
  · simpa only [erased,pc] using status

def supply (prior : BitState 187) (accept : Bool) : BitState 187 :=
  {prior with source := accept::prior.source}

theorem resume_bit {before : BitState 187} {upper lower word : Bits}
    (fit : Fits before) (represented : Endpoints (eraseState before) upper lower) (waiting : before.pc = 144)
    (middle : BoolList (eraseState before).heap (eraseState before).registers.c word) (accept : Bool) :
    ∃ pay out, Run resumeProgram (resumeSteps word accept) pay (supply before accept) [.request accept] out ∧
      Endpoints (eraseState out) (if accept then word else upper) (if accept then lower else (increment true word).1) ∧
      out.pc = 140 ∧ out.source = before.source ∧ Fits out ∧ (attempt resumeProgram out).result = none ∧
      pay+(attempt resumeProgram out).operations ≤
        completeBound 187 before.records before.heap.length (resumeSteps word accept) ∧
      ∃ more, (eraseState out).heap = (eraseState before).heap++more ∧
        more.length = if accept then 1 else 1+BinaryIncrementProgram.cells word := by
  let s := eraseState before
  obtain ⟨final,advanced,words,atEntry,source,added⟩ :=
    resume_high represented.dense represented.high represented.low middle accept (d := s.registers.d) (suffix := s.source)
  have start : eraseState (supply before accept) =
      control s.heap s.next s.registers.a s.registers.b s.registers.c s.registers.d (accept::s.source) 144 :=
    control_eta (eraseState (supply before accept)) represented.stack (pc := 144) waiting
  rw [← start] at advanced
  have fedFits : Fits (supply before accept) := fit
  obtain ⟨pay,out,run,erased,terminal,fee,tape⟩ :=
    terminating_simulation fedFits.2 advanced (resume_stop atEntry)
  refine ⟨pay,out,run,?_,(congrArg State.pc erased).trans atEntry,tape.trans source,
    ReusableAddressedHeap.run run fedFits,terminal,fee,?_⟩
  · simpa only [erased] using words
  · simpa only [erased] using added

def prepare (source : Bits) (gas : ℕ) : Option (AddressedExecutionReadback.Execution 187) :=
  AddressedExecutionReadback.execute resumeProgram gas (initial source)

def query (prior : BitState 187) (gas : ℕ) : Option (AddressedExecutionReadback.Execution 187) :=
  AddressedExecutionReadback.execute queryProgram gas prior

def resume (prior : BitState 187) (accept : Bool) (gas : ℕ) : Option (AddressedExecutionReadback.Execution 187) :=
  AddressedExecutionReadback.execute resumeProgram gas (supply prior accept)

def prepareFuel (width : ℕ) : ℕ := 12*(width+1)
def queryFuel (width : ℕ) : ℕ := 64*width+48
def resumeFuel (width : ℕ) : ℕ := 8*width+12

theorem prepare_steps_le {upper lower : Bits} {width : ℕ} (high : upper.length ≤ width) (low : lower.length ≤ width) :
    FramedBinaryOperands.readerSteps upper lower ≤ prepareFuel width := by
  unfold FramedBinaryOperands.readerSteps prepareFuel
  omega

theorem query_steps_le {upper lower : Bits} {width : ℕ} (high : upper.length ≤ width) (low : lower.length ≤ width) :
    querySteps upper lower ≤ queryFuel width := by
  have core := MachineBisectionStepProgram.steps_le upper lower
  unfold MachineBisectionStepProgram.steps MachineBisectionStepProgram.fuel at core
  unfold querySteps queryFuel
  split <;> omega

theorem resume_steps_le {word : Bits} {width : ℕ} (fit : word.length ≤ width) (accept : Bool) :
    resumeSteps word accept ≤ resumeFuel width := by
  have body := BinaryIncrementProgram.steps_bound word
  unfold resumeSteps resumeFuel
  split <;> omega

theorem prepare_spec (upper lower suffix : Bits) {width : ℕ} (high : upper.length ≤ width) (low : lower.length ≤ width) :
    ∃ result, prepare (FramedBinaryOperands.input upper lower++suffix) (prepareFuel width) = some result ∧
      Endpoints (eraseState result.state) upper lower ∧ result.state.pc = 140 ∧
      result.state.source = suffix ∧ Fits result.state := by
  obtain ⟨_,_,run,represented,atEntry,tape,fit,terminal,_⟩ := prepare_bit upper lower suffix
  exact ⟨_,AddressedExecutionReadback.execute_exact run terminal _ (prepare_steps_le high low),
    represented,atEntry,tape,fit⟩

theorem query_spec {before : BitState 187} {upper lower : Bits} {width : ℕ}
    (fit : Fits before) (represented : Endpoints (eraseState before) upper lower) (atEntry : before.pc = 140)
    (high : upper.length ≤ width) (low : lower.length ≤ width) :
    ∃ result, query before (queryFuel width) = some result ∧
      result.events = (MachineBisectionStepProgram.output upper lower).map Event.emit ∧
      Endpoints (eraseState result.state) upper lower ∧ result.state.source = before.source ∧ Fits result.state ∧
      (∃ more, (eraseState result.state).heap = (eraseState before).heap++more ∧ more.length ≤
        BinaryComparisonProgram.cells upper lower+1+BinaryAdditionProgram.cells false upper lower) ∧
      if (lessEqual upper lower).1 then result.state.pc = 146
      else result.state.pc = 144 ∧ BoolList (eraseState result.state).heap (eraseState result.state).registers.c
        (MachineBisectionStepProgram.payload upper lower) := by
  obtain ⟨_,_,run,words,tape,fits,terminal,_,grew,result⟩ := query_bit fit represented atEntry
  exact ⟨_,AddressedExecutionReadback.execute_exact run terminal _ (query_steps_le high low),
    rfl,words,tape,fits,grew,result⟩

theorem resume_spec {before : BitState 187} {upper lower word : Bits} {width : ℕ}
    (fit : Fits before) (represented : Endpoints (eraseState before) upper lower) (waiting : before.pc = 144)
    (middle : BoolList (eraseState before).heap (eraseState before).registers.c word)
    (wordFits : word.length ≤ width) (accept : Bool) :
    ∃ result, resume before accept (resumeFuel width) = some result ∧ result.events = [.request accept] ∧
      Endpoints (eraseState result.state) (if accept then word else upper)
        (if accept then lower else (increment true word).1) ∧ result.state.pc = 140 ∧
      result.state.source = before.source ∧ Fits result.state ∧
      ∃ more, (eraseState result.state).heap = (eraseState before).heap++more ∧
        more.length = if accept then 1 else 1+BinaryIncrementProgram.cells word := by
  obtain ⟨_,_,run,words,ready,tape,fits,terminal,_,grew⟩ := resume_bit fit represented waiting middle accept
  exact ⟨_,AddressedExecutionReadback.execute_exact run terminal _ (resume_steps_le wordFits accept),
    rfl,words,ready,tape,fits,grew⟩

end DirectedFlowCutGap.AddressedBisectionService
