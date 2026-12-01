import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.EncodedVertexAmplification
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.InputExpressionProgram
import DirectedFlowCutGap.PhysicalCoverAccess

/-! A fixed arithmetic table computes the solver's round draw bound from a
binary dimension and emits its complete result word. -/
namespace DirectedFlowCutGap.MachineRoundDrawBound

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PhysicalCoverAccess (Read)
open ConcreteExpressionProgram (Term)

def body : Term :=
  let dimension : Term := .input 0
  let network : Term := .binary true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))
    (.binary true dimension dimension)
  let square : Term := .binary true network network
  .binary true (.binary false (.binary true square network) (.cons false (.cons true .nil)))
    (.binary true (.cons false (.cons true .nil)) square)

def output (dimension : Bits) : Bits := ConcreteExpressionProgram.evaluate ![dimension,[],[]] body

theorem output_value (dimension : Bits) :
    value (output dimension) = EncodedVertexAmplification.roundDrawBound (value dimension) := by
  simp only [output,body,ConcreteExpressionProgram.evaluate,ite_true,Bool.false_eq_true,ite_false,
    (mul_spec _ _).1,(add_spec _ _ _).1,EncodedVertexAmplification.roundDrawBound,EncodedUniformRounding.drawBound]
  simp [value]
  ring

def input (dimension : Bits) : Bits :=
  SelfDelimitedWordProgram.encode dimension++SelfDelimitedWordProgram.encode []++SelfDelimitedWordProgram.encode []

private abbrev base := InputExpressionProgram.capacity body
private abbrev capacity := base+5

private def arithmeticLabel (pc : Fin base) : Fin capacity := ⟨pc.val,by
  change pc.val < base+5
  have := pc.isLt
  omega⟩
private def emitLabel (pc : Fin 5) : Fin capacity := ⟨base+pc.val,by
  change base+pc.val < base+5
  have := pc.isLt
  omega⟩
private def boundary : Fin base := InputExpressionProgram.expressionLabel body (ConcreteExpressionProgram.exit body)

def program : Program capacity := fun pc =>
  if pc.val = boundary.val then .move .r0 .r3 (emitLabel 0)
  else if fit : pc.val < base then
    ReferenceProgramLabels.instruction arithmeticLabel (InputExpressionProgram.program body ⟨pc.val,fit⟩)
  else
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-base,by
      have bound : pc.val < base+5 := pc.isLt
      omega⟩)

private theorem arithmetic_slots (pc : Fin base) (live : InputExpressionProgram.program body pc ≠ .halt) :
    program (arithmeticLabel pc) =
      ReferenceProgramLabels.instruction arithmeticLabel (InputExpressionProgram.program body pc) := by
  by_cases arrived : pc.val = boundary.val
  · have equal : pc = boundary := Fin.ext arrived
    subst pc
    exact (live (by decide)).elim
  · simp [program,arithmeticLabel,arrived,pc.isLt]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  have fit := boundary.isLt
  have different : base+pc.val ≠ boundary.val := by omega
  have beyond : ¬base+pc.val < base := by omega
  have index : base+pc.val-base = pc.val := by omega
  simp [program,emitLabel,different,beyond,index]

def initial (source : Bits) : BitState capacity :=
  ⟨[],[],⟨[],[],[],[]⟩,[],arithmeticLabel (InputExpressionProgram.initial body source).pc,source⟩

def steps (dimension : Bits) : ℕ :=
  InputExpressionProgram.instructions body dimension [] []+1+(4*(output dimension).length+1)

theorem compute_bit (dimension suffix : Bits) :
    ∃ charge out, Run program (steps dimension) charge (initial (input dimension++suffix))
        ((input dimension).map Event.request++(output dimension).map Event.emit) out ∧
      out.source = suffix ∧ out.pc = emitLabel 4 ∧ out.stack = [] ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound capacity 1 0 (steps dimension) := by
  obtain ⟨calculated,high,word,_,suffixRead,pc,stack,_,_,_⟩ :=
    InputExpressionProgram.run_high body dimension [] [] suffix
  let prior := ReferenceProgramLabels.state arithmeticLabel calculated
  have start : ReferenceProgramLabels.state arithmeticLabel (eraseState (InputExpressionProgram.initial body
      (SelfDelimitedWordProgram.encode dimension++SelfDelimitedWordProgram.encode []++
        SelfDelimitedWordProgram.encode []++suffix))) = eraseState (initial (input dimension++suffix)) := by
    rfl
  have evaluate : NaturalRun program (InputExpressionProgram.instructions body dimension [] [])
      (eraseState (initial (input dimension++suffix))) ((input dimension).map Event.request) prior := by
    simpa only [start,input] using
      ReferenceProgramLabels.run arithmeticLabel (InputExpressionProgram.program body) program arithmetic_slots high
  obtain ⟨tail,last,emitted,_⟩ := HeapWordEmit.emit word calculated.next calculated.registers.b calculated.registers.c
    calculated.registers.d [] calculated.source
  let middle := ReferenceProgramLabels.state emitLabel
    (HeapWordEmit.state calculated.heap calculated.next calculated.registers.d calculated.registers.b calculated.registers.c
      calculated.registers.d [] calculated.source 0)
  let final := ReferenceProgramLabels.state emitLabel
    (HeapWordEmit.state calculated.heap calculated.next tail calculated.registers.b last
      calculated.registers.d [] calculated.source 4)
  have streamed : NaturalRun program (4*(output dimension).length+1) middle ((output dimension).map Event.emit) final :=
    ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun loc _ => emit_slots loc) emitted
  have entering : tickNatural program prior = some ⟨middle,[],0⟩ := by
    have slot : prior.pc = arithmeticLabel boundary := congrArg arithmeticLabel pc
    have instruction : program (arithmeticLabel boundary) = .move .r0 .r3 (emitLabel 0) := by simp [program,arithmeticLabel]
    unfold tickNatural
    rw [slot,instruction]
    cases stored : calculated.registers with
    | mk a b c d =>
      simp [prior,middle,ReferenceProgramLabels.state,HeapWordEmit.state,stack,stored,
        Registers.get,Registers.set]
  have emitRun : NaturalRun program (1+(4*(output dimension).length+1)) prior ((output dimension).map Event.emit) final := by
    simpa only [Nat.add_comm 1,List.nil_append] using NaturalRun.step entering streamed
  have composed : NaturalRun program (steps dimension) (eraseState (initial (input dimension++suffix)))
      ((input dimension).map Event.request++(output dimension).map Event.emit) final := by
    simpa only [steps,Nat.add_assoc] using ConcreteExpressionProgram.append_run evaluate emitRun
  have stop : tickNatural program final = none := by
    have atEnd : final.pc = emitLabel 4 := rfl
    have instruction : program (emitLabel 4) = .halt := (emit_slots 4).trans rfl
    simp [tickNatural,atEnd,instruction]
  have bounded : (initial (input dimension++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded composed stop
  have empty : out.stack = [] := by
    have stackValue : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using stackValue
  exact ⟨charge,out,run,source.trans suffixRead,congrArg State.pc erased,empty,halt,paid⟩

private def emitted : List Event → Bits
  | [] => []
  | .request _ :: more => emitted more
  | .emit bit :: more => bit :: emitted more

private theorem emitted_trace (source answer : Bits) :
    emitted (source.map Event.request++answer.map Event.emit) = answer := by
  induction source with
  | nil =>
    induction answer with
    | nil => rfl
    | cons bit more ih => simp only [List.map_nil,List.nil_append,List.map_cons,emitted,List.cons.injEq,true_and] at ih ⊢; exact ih
  | cons _ _ ih => exact ih

private def instructionCoefficient : ℕ :=
  ConcreteExpressionBounds.cost body+20+4*ConcreteExpressionBounds.width body+2

/-- The fuel is selected from the supplied dimension width alone. -/
def fuel {R : Type*} [Semiring R] (width : R) : R :=
  (instructionCoefficient : R)*(width+1)^2

private theorem output_length (dimension : Bits) :
    (output dimension).length ≤ ConcreteExpressionBounds.width body*(dimension.length+1) := by
  apply (ConcreteExpressionBounds.evaluate_bounds ![dimension,[],[]] body dimension.length ?_).1
  intro i
  fin_cases i <;> simp

private theorem steps_le (dimension : Bits) : steps dimension ≤ fuel dimension.length := by
  let size := dimension.length+1
  have read := InputExpressionProgram.instructions_bound body dimension [] []
  simp only [List.length_nil,Nat.add_zero] at read
  have span : size ≤ size^2 := by dsimp only [size]; nlinarith
  have one : 1 ≤ size^2 := (show 1 ≤ size by omega).trans span
  have outputBound := Nat.mul_le_mul_left 4 ((output_length dimension).trans (Nat.mul_le_mul_left _ span))
  unfold steps
  calc
    _ ≤ (ConcreteExpressionBounds.cost body+20)*size^2+size^2+(4*(ConcreteExpressionBounds.width body*size^2)+size^2) :=
      Nat.add_le_add (Nat.add_le_add read one) (Nat.add_le_add outputBound one)
    _ = fuel dimension.length := by
      change _ = _ * size^2
      simp only [instructionCoefficient,Nat.cast_id]
      generalize ConcreteExpressionBounds.cost body = cost
      generalize ConcreteExpressionBounds.width body = width
      ring

private def observeProgram {slots : ℕ} (machine : Program slots) (start : BitState slots)
    (terminal : Fin slots) (instructions : ℕ) : Read (Bits × Bits) :=
  match AddressedExecutionReadback.execute machine instructions start with
  | none => (none,4)
  | some finished =>
    let result := if finished.state.pc = terminal then some (emitted finished.events,finished.state.source) else none
    (result,finished.operations+4*finished.events.length+8)

def observe (source : Bits) (instructions : ℕ) : Read (Bits × Bits) :=
  observeProgram program (initial source) (emitLabel 4) instructions

def observationBudget {R : Type*} [Semiring R] (width : R) : R :=
  let gas := fuel width
  let control : R := (capacity+144 : ℕ)
  control*gas*(2+2*gas)^2+control*(2+gas)*(gas+1)+
    8*(2*width+3+(ConcreteExpressionBounds.width body : R)*(width+1))+8*(gas+1)+8

open Polynomial in
theorem observationBudget_eval (width : Polynomial ℕ) (size : ℕ) :
    (observationBudget width).eval size = observationBudget (width.eval size) := by
  simp only [observationBudget,fuel,eval_add,eval_mul,eval_pow,eval_natCast,eval_ofNat,eval_one]

private theorem terminalObservation_le (charge terminal slots count gas requests results cap : ℕ)
    (paid : charge+terminal ≤ completeBound slots 1 0 count) (enough : count ≤ gas) (outputCap : results ≤ cap) :
    charge+terminal+4*(requests+results)+8*(count+1)+4*(requests+results)+8 ≤
      (slots+144)*gas*(2+2*gas)^2+(slots+144)*(2+gas)*(gas+1)+8*(requests+cap)+8*(gas+1)+8 := by
  calc
    _ = charge+terminal+8*(requests+results)+8*(count+1)+8 := by ring
    _ ≤ completeBound slots 1 0 count+8*(requests+results)+8*(count+1)+8 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right paid _) _) _
    _ ≤ _ := by
      simp only [completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
      rw [show slots+16+128 = slots+144 by omega,show 1+2*count+1 = 2+2*count by omega,
        show 1+count+1 = 2+count by omega]
      gcongr

private theorem observeProgram_spec {slots t charge gas count cap : ℕ}
    {machine : Program slots} {start finish : BitState slots} {terminal : Fin slots}
    {source answer suffix : Bits}
    (run : Run machine t charge start (source.map Event.request++answer.map Event.emit) finish)
    (left : finish.source = suffix) (last : finish.pc = terminal)
    (halt : (attempt machine finish).result = none)
    (paid : charge+(attempt machine finish).operations ≤ completeBound slots 1 0 t)
    (enough : t ≤ gas) (length : source.length = count) (fits : answer.length ≤ cap) :
    let result := observeProgram machine start terminal gas
    result.1 = some (answer,suffix) ∧ result.2 ≤
      (slots+144)*gas*(2+2*gas)^2+(slots+144)*(2+gas)*(gas+1)+8*(count+cap)+8*(gas+1)+8 := by
  have found := AddressedExecutionReadback.execute_exact run halt gas enough
  simp only [observeProgram,found,last,ite_true,emitted_trace,left,List.length_append,List.length_map,true_and,length]
  exact terminalObservation_le charge (attempt machine finish).operations slots t gas count answer.length cap paid enough fits

theorem observe_spec (dimension suffix : Bits) :
    let result := observe (input dimension++suffix) (fuel dimension.length)
    result.1 = some (output dimension,suffix) ∧ result.2 ≤ observationBudget dimension.length := by
  obtain ⟨charge,out,run,left,last,_,halt,paid⟩ := compute_bit dimension suffix
  have length : (input dimension).length = 2*dimension.length+3 := by
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length,List.length_nil]
  exact observeProgram_spec run left last halt paid (steps_le dimension) length (output_length dimension)

private def decodeObserved (read : Read (Bits × Bits)) (prep : ℕ) : ℕ × ℕ :=
  match read.1 with
  | none => (0,prep+read.2+8)
  | some (word,_) =>
    let decoded := BinaryNaturalView.decode word
    (decoded.1,prep+read.2+decoded.2+8)

private def runMeasured (frame : Bits → Bits) (machine : Bits → Read (Bits × Bits)) (dimension : ℕ) : ℕ × ℕ :=
  let encoded := BinaryNaturalView.encode dimension
  decodeObserved (machine encoded.1) (encoded.2+8*((frame encoded.1).length+1))

private def measureDraw (words : Bits) : Read (Bits × Bits) :=
  observe (input words++[]) (fuel words.length)

/-- Evaluate the fixed arithmetic machine with the binary encoding of the
dimension. The surrounding charge includes source framing and output decoding. -/
def runNat (dimension : ℕ) : ℕ × ℕ :=
  runMeasured input measureDraw dimension

def naturalBudget {R : Type*} [Semiring R] (width : R) : R :=
  16*(width+1)^2+8*(2*width+4)+observationBudget width+
    16*((ConcreteExpressionBounds.width body : R)*(width+1)+1)^2+8

open Polynomial in
theorem naturalBudget_eval (width : Polynomial ℕ) (size : ℕ) :
    (naturalBudget width).eval size = naturalBudget (width.eval size) := by
  simp only [naturalBudget,observationBudget_eval,eval_add,eval_mul,eval_pow,eval_natCast,eval_ofNat,eval_one]

theorem naturalBudget_mono {w W : ℕ} (fits : w ≤ W) : naturalBudget w ≤ naturalBudget W := by
  simp only [naturalBudget,observationBudget,fuel,Nat.cast_id]
  gcongr

private theorem runMeasured_spec (frame : Bits → Bits) (machine : Bits → Read (Bits × Bits))
    (expected model : ℕ → ℕ) (maximum : ℕ)
    (frameLength : ∀ words, (frame words).length = 2*words.length+3)
    (computes : ∀ words, ∃ output,
      (machine words).1 = some (output,[]) ∧ (machine words).2 ≤ model words.length ∧
      value output = expected (value words) ∧ output.length ≤ maximum*(words.length+1))
    (dimension : ℕ) :
    (runMeasured frame machine dimension).1 = expected dimension ∧
      (runMeasured frame machine dimension).2 ≤ 16*(dimension.size+1)^2+8*(2*dimension.size+4)+
        model dimension.size+16*(maximum*(dimension.size+1)+1)^2+8 := by
  let encoded := BinaryNaturalView.encode dimension
  let wire := frame encoded.1
  let seen := machine encoded.1
  obtain ⟨result,observed,readFee,exactValue,padded⟩ := computes encoded.1
  have width : encoded.1.length = dimension.size := by
    simp only [encoded,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have framed : wire.length+1 = 2*dimension.size+4 := by
    simp only [wire,frameLength,width]
  have encodingFee : encoded.2 ≤ 16*(dimension.size+1)^2 := BinaryNaturalView.encode_paid dimension
  have decodedFee := (BinaryNaturalView.decode_paid result).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right padded 1) 2))
  rw [width] at decodedFee readFee
  have valueEq := exactValue.trans (congrArg expected (BinaryNaturalView.encode_value dimension))
  let prep := encoded.2+8*(wire.length+1)
  change (decodeObserved seen prep).1 = _ ∧ (decodeObserved seen prep).2 ≤ _
  change seen.1 = some (result,[]) at observed
  simp only [decodeObserved,observed]
  refine ⟨(BinaryNaturalView.decode_value _).trans valueEq,?_⟩
  change encoded.2+8*(wire.length+1)+seen.2+(BinaryNaturalView.decode result).2+8 ≤ _
  rw [framed]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right encodingFee _) readFee) decodedFee) _

private theorem frame_length (words : Bits) : (input words).length = 2*words.length+3 := by
  simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length,List.length_nil]

private theorem measureDraw_spec (words : Bits) : ∃ result,
    (measureDraw words).1 = some (result,[]) ∧ (measureDraw words).2 ≤ observationBudget words.length ∧
    value result = EncodedVertexAmplification.roundDrawBound (value words) ∧
    result.length ≤ ConcreteExpressionBounds.width body*(words.length+1) :=
  ⟨output words,(observe_spec words []).1,(observe_spec words []).2,output_value words,output_length words⟩

theorem runNat_spec (dimension : ℕ) :
    (runNat dimension).1 = EncodedVertexAmplification.roundDrawBound dimension ∧
      (runNat dimension).2 ≤ naturalBudget dimension.size :=
  runMeasured_spec input measureDraw EncodedVertexAmplification.roundDrawBound observationBudget
    (ConcreteExpressionBounds.width body) frame_length measureDraw_spec dimension

end DirectedFlowCutGap.MachineRoundDrawBound
