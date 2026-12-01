import DirectedFlowCutGap.AddressedWordOutput
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.InputMultiplicationProgram
import DirectedFlowCutGap.ConcreteExpressionProgram

/-! Multiply two self-delimited binary words and emit the full product.
The program uses the existing schoolbook multiplication, with its literal
output padding and sufficient fuel derived from the supplied widths. -/
namespace DirectedFlowCutGap.MachineNaturalProduct

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead

def operandLabel (pc : Fin 116) : Fin 121 := ⟨pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 121 := ⟨116+pc.val,by omega⟩

def program : Program 121 := fun pc =>
  if pc.val = 95 then .move .r0 .r3 (emitLabel 0)
  else if h : pc.val < 116 then
    ReferenceProgramLabels.instruction operandLabel (InputMultiplicationProgram.program ⟨pc.val,h⟩)
  else
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-116,by omega⟩)

private theorem operand_slots (pc : Fin 116) (running : InputMultiplicationProgram.program pc ≠ .halt) :
    program (operandLabel pc) =
      ReferenceProgramLabels.instruction operandLabel (InputMultiplicationProgram.program pc) := by
  by_cases finished : pc.val = 95
  · have equal : pc = 95 := Fin.ext finished
    subst pc
    exact (running rfl).elim
  · simp [program,operandLabel,finished,pc.isLt]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 116+pc.val ≠ 95 by omega,show ¬116+pc.val < 116 by omega]

def input (left right : Bits) : Bits := SelfDelimitedWordProgram.encode left++SelfDelimitedWordProgram.encode right
def initial (source : Bits) : BitState 121 := ⟨[],[],⟨[],[],[],[]⟩,[],operandLabel 105,source⟩

def steps (left right : Bits) : ℕ :=
  InputMultiplicationProgram.instructions left right+1+(4*(mul left right).1.length+1)

theorem compute_bit (left right suffix : Bits) :
    ∃ charge out, Run program (steps left right) charge (initial (input left right++suffix))
        ((input left right).map Event.request++(mul left right).1.map Event.emit) out ∧
      out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧ (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 121 1 0 (steps left right) := by
  obtain ⟨calculated,witness,represented,_,_,readTape,pc,stack,_,_,_⟩ := InputMultiplicationProgram.run_high left right suffix
  let prior := ReferenceProgramLabels.state operandLabel calculated
  have start : ReferenceProgramLabels.state operandLabel (eraseState (InputMultiplicationProgram.initial
      (SelfDelimitedWordProgram.encode left++SelfDelimitedWordProgram.encode right++suffix))) =
        eraseState (initial (input left right++suffix)) := rfl
  have multiplied : NaturalRun program (InputMultiplicationProgram.instructions left right)
      (eraseState (initial (input left right++suffix))) ((input left right).map Event.request) prior := by
    simpa only [start,prior,input] using
      ReferenceProgramLabels.run operandLabel InputMultiplicationProgram.program program operand_slots witness
  obtain ⟨last,flag,returned,_⟩ := HeapWordEmit.emit represented calculated.next calculated.registers.b calculated.registers.c
    calculated.registers.d [] calculated.source
  let middle := ReferenceProgramLabels.state emitLabel (HeapWordEmit.state calculated.heap calculated.next calculated.registers.d
    calculated.registers.b calculated.registers.c calculated.registers.d [] calculated.source 0)
  let final := ReferenceProgramLabels.state emitLabel (HeapWordEmit.state calculated.heap calculated.next last
    calculated.registers.b flag calculated.registers.d [] calculated.source 4)
  have emitting : NaturalRun program (4*(mul left right).1.length+1) middle ((mul left right).1.map Event.emit) final :=
    ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun label _ => emit_slots label) returned
  have which : prior.pc = operandLabel 95 := congrArg operandLabel pc
  have step : tickNatural program prior = some ⟨middle,[],0⟩ := by
    unfold tickNatural
    rw [which,show program (operandLabel 95) = .move .r0 .r3 (emitLabel 0) from rfl]
    cases fields : calculated.registers
    simp [prior,middle,ReferenceProgramLabels.state,HeapWordEmit.state,stack,fields,Registers.get,Registers.set]
  have whole : NaturalRun program (steps left right) (eraseState (initial (input left right++suffix)))
      ((input left right).map Event.request++(mul left right).1.map Event.emit) final := by
    simpa only [steps,List.nil_append,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1] using
      ConcreteExpressionProgram.append_run multiplied (NaturalRun.step step emitting)
  have stop : tickNatural program final = none := by
    have atEnd : final.pc = emitLabel 4 := rfl
    have instruction : program (emitLabel 4) = .halt := (emit_slots 4).trans rfl
    simp only [tickNatural,atEnd,instruction]
  have bounded : (initial (input left right++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,tape⟩ := terminating_simulation bounded whole stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,tape.trans readTape,frames,congrArg State.pc erased,halt,paid⟩

def fuel {R : Type*} [Semiring R] (width : R) : R := 160*(width+1)^2

theorem output_length (left right : Bits) : (mul left right).1.length ≤ 2*(left.length+right.length)+1 := by
  have fits := (mul_spec left right).2.1
  omega

theorem steps_le (left right : Bits) : steps left right ≤ fuel (left.length+right.length) := by
  have mult := BinaryMultiplicationProgram.steps_bound left right
  have resultLength := output_length left right
  let width := left.length+right.length
  have a : left.length+1 ≤ width+1 := by dsimp only [width]; omega
  have b : left.length+right.length+2 ≤ 2*(width+1) := by dsimp only [width]; omega
  have upper := mult.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 64 a) b)
  rw [show 64*(width+1)*(2*(width+1)) = 128*(width+1)^2 by ring] at upper
  have square : width+1 ≤ (width+1)^2 := by nlinarith
  have overhead : 14*width+18 ≤ 32*(width+1)^2 := by omega
  change (mul left right).1.length ≤ 2*width+1 at resultLength
  unfold steps InputMultiplicationProgram.instructions fuel
  change _ ≤ 160*(width+1)^2
  dsimp only [width] at *
  omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits×Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def budget {R : Type*} [Semiring R] (width : R) : R :=
  AddressedWordOutput.budget 121 (fuel width) (2*width+2) (2*width+1)

open Polynomial in
theorem budget_eval (width : Polynomial ℕ) (x : ℕ) :
    (budget width).eval x = budget (width.eval x) := by
  simp only [budget,AddressedWordOutput.budget_eval,fuel,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem observe_spec (left right suffix : Bits) :
    let result := observe (input left right++suffix) (fuel (left.length+right.length))
    result.1 = some ((mul left right).1,suffix) ∧ result.2 ≤ budget (left.length+right.length) := by
  obtain ⟨_,_,run,tape,_,last,stop,paid⟩ := compute_bit left right suffix
  have encoded : (input left right).length ≤ 2*(left.length+right.length)+2 := by
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  exact AddressedWordOutput.observe_spec run stop last tape paid (steps_le left right) encoded (output_length left right)

private def decodeObservation (seen : PhysicalCoverAccess.Read (Bits × Bits)) (setup : ℕ) : ℕ × ℕ :=
  match seen.1 with
  | none => (0,setup+seen.2+8)
  | some (word,_) =>
    let parsed := BinaryNaturalView.decode word
    (parsed.1,setup+seen.2+parsed.2+8)

/-- Multiply typed naturals via the fixed addressed program, with separate
recorded charges for the binary adapters at each end. -/
def runNat (left right : ℕ) : ℕ × ℕ :=
  let a := BinaryNaturalView.encode left
  let b := BinaryNaturalView.encode right
  let source := input a.1 b.1
  let read := observe (source++[]) (fuel (a.1.length+b.1.length))
  decodeObservation read (a.2+b.2+8*(source.length+1))

def naturalBudget {R : Type*} [Semiring R] (width : R) : R :=
  32*(width+1)^2+8*(2*width+3)+budget width+16*(2*width+2)^2+8

open Polynomial in
theorem naturalBudget_eval (width : Polynomial ℕ) (x : ℕ) :
    (naturalBudget width).eval x = naturalBudget (width.eval x) := by
  simp only [naturalBudget,budget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem naturalBudget_mono {a b : ℕ} (width : a ≤ b) : naturalBudget a ≤ naturalBudget b := by
  simp only [naturalBudget,budget,AddressedWordOutput.budget,fuel]
  gcongr

set_option maxRecDepth 4096 in
theorem runNat_spec (left right : ℕ) :
    (runNat left right).1 = left*right ∧
      (runNat left right).2 ≤ naturalBudget (left.size+right.size) := by
  let a := BinaryNaturalView.encode left
  let b := BinaryNaturalView.encode right
  let source := input a.1 b.1
  let read := observe (source++[]) (fuel (a.1.length+b.1.length))
  let setup := a.2+b.2+8*(source.length+1)
  let width := left.size+right.size
  obtain ⟨found,fee⟩ := observe_spec a.1 b.1 []
  change read.1 = some ((mul a.1 b.1).1,[]) at found
  change read.2 ≤ budget (a.1.length+b.1.length) at fee
  have first : a.1.length = left.size := by
    simp only [a,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have second : b.1.length = right.size := by
    simp only [b,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  rw [first,second] at fee
  have framed : source.length+1 = 2*width+3 := by
    simp only [source,input,List.length_append,SelfDelimitedWordProgram.encode_length,first,second,width]
    omega
  have boundA : left.size+1 ≤ width+1 := by dsimp only [width]; omega
  have boundB : right.size+1 ≤ width+1 := by dsimp only [width]; omega
  have paidA := (BinaryNaturalView.encode_paid left).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left boundA 2))
  have paidB := (BinaryNaturalView.encode_paid right).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left boundB 2))
  have openFee : a.2+b.2 ≤ 32*(width+1)^2 := by
    change a.2 ≤ 16*(width+1)^2 at paidA
    change b.2 ≤ 16*(width+1)^2 at paidB
    omega
  have response : value (mul a.1 b.1).1 = left*right := by
    rw [(mul_spec _ _).1]
    exact congrArg₂ (·*·) (BinaryNaturalView.encode_value left) (BinaryNaturalView.encode_value right)
  have wordLength := output_length a.1 b.1
  rw [first,second] at wordLength
  have acceptWidth : (mul a.1 b.1).1.length+1 ≤ 2*width+2 := by dsimp only [width]; omega
  have decoded := (BinaryNaturalView.decode_paid (mul a.1 b.1).1).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left acceptWidth 2))
  change (decodeObservation read setup).1 = left*right ∧ (decodeObservation read setup).2 ≤ naturalBudget width
  simp only [decodeObservation,found]
  refine ⟨(BinaryNaturalView.decode_value _).trans response,?_⟩
  change a.2+b.2+8*(source.length+1)+read.2+(BinaryNaturalView.decode (mul a.1 b.1).1).2+8 ≤ _
  rw [framed]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right openFee _) fee) decoded) _

end DirectedFlowCutGap.MachineNaturalProduct
