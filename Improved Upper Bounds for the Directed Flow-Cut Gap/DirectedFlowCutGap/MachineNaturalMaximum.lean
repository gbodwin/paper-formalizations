import DirectedFlowCutGap.MachineNaturalSum
import DirectedFlowCutGap.BinaryMaximumExecution

/-! Compute the maximum of two literal, self-delimited natural words in
one fixed addressed program. The selected operand retains its padding. -/
namespace DirectedFlowCutGap.MachineNaturalMaximum

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead PackedBooleanConstructor

private def firstLabel (pc : Fin 10) : Fin 81 := ⟨pc.val,by omega⟩
private def secondLabel (pc : Fin 10) : Fin 81 := ⟨10+pc.val,by omega⟩
private def maxLabel (pc : Fin 56) : Fin 81 := ⟨20+pc.val,by omega⟩
private def emitLabel (pc : Fin 5) : Fin 81 := ⟨76+pc.val,by omega⟩

def program : Program 81 := fun pc =>
  if pc.val = 8 then .move .r0 .r3 (secondLabel 9)
  else if pc.val = 18 then .move .r1 .r3 (maxLabel 54)
  else if pc.val = 75 then .move .r0 .r3 (emitLabel 0)
  else if h : pc.val < 10 then
    ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program ⟨pc.val,h⟩)
  else if h : pc.val < 20 then
    ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program ⟨pc.val-10,by omega⟩)
  else if h : pc.val < 76 then
    ReferenceProgramLabels.instruction maxLabel (BinaryMaximumProgram.program ⟨pc.val-20,by omega⟩)
  else
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-76,by omega⟩)

private theorem first_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (firstLabel pc) = ReferenceProgramLabels.instruction firstLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,firstLabel,SelfDelimitedWordProgram.program]

private theorem second_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (secondLabel pc) = ReferenceProgramLabels.instruction secondLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,secondLabel,SelfDelimitedWordProgram.program]

private theorem max_slots (pc : Fin 56) (running : BinaryMaximumProgram.program pc ≠ .halt) :
    program (maxLabel pc) = ReferenceProgramLabels.instruction maxLabel (BinaryMaximumProgram.program pc) := by
  by_cases last : pc.val = 55
  · have eq : pc = 55 := Fin.ext last
    subst pc
    exact (running rfl).elim
  · simp [program,maxLabel,show 20+pc.val ≠ 8 by omega,show 20+pc.val ≠ 18 by omega,
      show 20+pc.val ≠ 75 by omega,show ¬ 20+pc.val < 10 by omega,
      show ¬ 20+pc.val < 20 by omega,show 20+pc.val < 76 by omega]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 76+pc.val ≠ 8 by omega,show 76+pc.val ≠ 18 by omega,
    show 76+pc.val ≠ 75 by omega,show ¬ 76+pc.val < 10 by omega,
    show ¬ 76+pc.val < 20 by omega,show ¬ 76+pc.val < 76 by omega]

def input (left right : Bits) : Bits := SelfDelimitedWordProgram.encode left ++ SelfDelimitedWordProgram.encode right

def initial (source : Bits) : BitState 81 := ⟨[],[],⟨[],[],[],[]⟩,[],firstLabel 9,source⟩

abbrev output (left right : Bits) : Bits := (BinaryFractionalGuesses.maximum left right).1

def steps (left right : Bits) : ℕ :=
  (6*left.length+5)+1+(6*right.length+5)+1+(BinaryMaximumProgram.steps left right+1)+1+
    (4*(output left right).length+1)

private def control (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 81) : NaturalState 81 :=
  ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

theorem compute_bit (left right suffix : Bits) :
    ∃ charge out, Run program (steps left right) charge (initial (input left right++suffix))
      ((input left right).map Event.request++(output left right).map Event.emit) out ∧
      out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧ (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 81 1 0 (steps left right) := by
  let rest := SelfDelimitedWordProgram.encode right++suffix
  obtain ⟨leftCells,leftRoot,leftLength,leftRun,hasLeft⟩ :=
    InputAdditionProgram.reader_high left rest [] 0 0 0 0 0 rfl
  let leftNext := 3*left.length+2
  obtain ⟨rightCells,rightRoot,rightLength,rightRun,hasRight⟩ :=
    InputAdditionProgram.reader_high right suffix leftCells leftNext leftRoot 0 0 leftRoot leftLength.symm
  let both := leftCells++rightCells
  let next := leftNext+3*right.length+2
  have dense : next = both.length := by
    simp [next,both,leftNext,leftLength,rightLength,add_assoc]
  have leftCopied : BoolList both leftRoot left := boolList_extend (by simpa using hasLeft) _
  obtain ⟨compareCells,_,compared,selected⟩ := BinaryMaximumProgram.maximum leftCopied hasRight
    next 0 rightRoot dense [] suffix
  let maxRoot := BinaryMaximumProgram.pointer left right leftRoot rightRoot
  let afterMax := both++compareCells
  let emitNext := next+compareCells.length
  obtain ⟨last,flag,emitted,_⟩ := HeapWordEmit.emit selected emitNext rightRoot 0 maxRoot [] suffix
  have first : NaturalRun program (6*left.length+5) (eraseState (initial (input left right++suffix)))
      ((SelfDelimitedWordProgram.encode left).map Event.request)
      (control leftCells leftNext 0 0 0 leftRoot rest (firstLabel 8)) := by
    simpa [control,leftNext,input,rest,initial,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,
      eraseState,State.map,Registers.map,value,List.append_assoc] using
      ReferenceProgramLabels.run firstLabel SelfDelimitedWordProgram.program program first_slots leftRun
  have second : NaturalRun program (6*right.length+5)
      (control leftCells leftNext leftRoot 0 0 leftRoot rest (secondLabel 9))
      ((SelfDelimitedWordProgram.encode right).map Event.request)
      (control both next leftRoot 0 0 rightRoot suffix (secondLabel 8)) := by
    simpa [control,both,next,rest,add_assoc,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state] using
      ReferenceProgramLabels.run secondLabel SelfDelimitedWordProgram.program program second_slots rightRun
  have maximumRun : NaturalRun program (BinaryMaximumProgram.steps left right+1)
      (control both next leftRoot rightRoot 0 rightRoot suffix (maxLabel 54)) []
      (control afterMax emitNext leftRoot rightRoot 0 maxRoot suffix (maxLabel 55)) := by
    simpa [control,afterMax,emitNext,maxRoot,ReferenceProgramLabels.state,BinaryMaximumProgram.state] using
      ReferenceProgramLabels.run maxLabel BinaryMaximumProgram.program program max_slots compared
  let final := control afterMax emitNext last rightRoot flag maxRoot suffix (emitLabel 4)
  have emitRun : NaturalRun program (4*(output left right).length+1)
      (control afterMax emitNext maxRoot rightRoot 0 maxRoot suffix (emitLabel 0))
      ((output left right).map Event.emit) final := by
    simpa [control,final,afterMax,emitNext,maxRoot,ReferenceProgramLabels.state,HeapWordEmit.state] using
      ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun pc _ => emit_slots pc) emitted
  have enterSecond : tickNatural program (control leftCells leftNext 0 0 0 leftRoot rest (firstLabel 8)) =
      some ⟨control leftCells leftNext leftRoot 0 0 leftRoot rest (secondLabel 9),[],0⟩ := rfl
  have enterMax : tickNatural program (control both next leftRoot 0 0 rightRoot suffix (secondLabel 8)) =
      some ⟨control both next leftRoot rightRoot 0 rightRoot suffix (maxLabel 54),[],0⟩ := rfl
  have enterEmit : tickNatural program (control afterMax emitNext leftRoot rightRoot 0 maxRoot suffix (maxLabel 55)) =
      some ⟨control afterMax emitNext maxRoot rightRoot 0 maxRoot suffix (emitLabel 0),[],0⟩ := rfl
  have whole : NaturalRun program (steps left right) (eraseState (initial (input left right++suffix)))
      ((input left right).map Event.request++(output left right).map Event.emit) final := by
    simpa only [steps,input,List.map_append,List.nil_append,List.append_nil,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm,List.append_assoc] using
      ConcreteExpressionProgram.append_run first (NaturalRun.step enterSecond
        (ConcreteExpressionProgram.append_run second (NaturalRun.step enterMax
          (ConcreteExpressionProgram.append_run maximumRun (NaturalRun.step enterEmit emitRun)))))
  have stop : tickNatural program final = none := by
    have atEnd : final.pc = emitLabel 4 := rfl
    have halted : program (emitLabel 4) = .halt := (emit_slots 4).trans rfl
    simp only [tickNatural,atEnd,halted]
  have bounded : (initial (input left right++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,tape⟩ := terminating_simulation bounded whole stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,tape,frames,congrArg State.pc erased,halt,paid⟩

def fuel {R : Type*} [Semiring R] (width : R) : R := 40*(width+1)

theorem output_length (left right : Bits) : (output left right).length ≤ left.length+right.length := by
  by_cases h : (lessEqual left right).1 = true <;> simp [output,BinaryFractionalGuesses.maximum,h]

theorem steps_le (left right : Bits) : steps left right ≤ fuel (left.length+right.length) := by
  have compared := BinaryMaximumProgram.steps_bound left right
  have out := output_length left right
  unfold steps fuel BinaryMaximumProgram.inputSteps at *
  omega

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  AddressedWordOutput.observe program (initial source) (emitLabel 4) gas

def budget {R : Type*} [Semiring R] (width : R) : R :=
  AddressedWordOutput.budget 81 (fuel width) (2*width+2) width

open Polynomial in
theorem budget_eval (width : Polynomial ℕ) (x : ℕ) :
    (budget width).eval x = budget (width.eval x) := by
  simp only [budget,AddressedWordOutput.budget_eval,fuel,eval_add,eval_mul,eval_ofNat,eval_one]

theorem observe_spec (left right suffix : Bits) :
    let seen := observe (input left right++suffix) (fuel (left.length+right.length))
    seen.1 = some (output left right,suffix) ∧ seen.2 ≤ budget (left.length+right.length) := by
  obtain ⟨_,_,run,tape,_,last,stop,paid⟩ := compute_bit left right suffix
  have encoded : (input left right).length ≤ 2*(left.length+right.length)+2 := by
    simp only [input,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  exact AddressedWordOutput.observe_spec run stop last tape paid (steps_le left right) encoded (output_length left right)

private def decode (seen : PhysicalCoverAccess.Read (Bits × Bits)) (setup : ℕ) : ℕ × ℕ :=
  match seen.1 with
  | none => (0,setup+seen.2+8)
  | some (word,_) =>
    let parsed := BinaryNaturalView.decode word
    (parsed.1,setup+seen.2+parsed.2+8)

/-- Run the addressed maximum with charged natural-word adapters. -/
def runNat (left right : ℕ) : ℕ × ℕ :=
  let a := BinaryNaturalView.encode left
  let b := BinaryNaturalView.encode right
  let source := input a.1 b.1
  decode (observe (source++[]) (fuel (a.1.length+b.1.length))) (a.2+b.2+8*(source.length+1))

def naturalBudget {R : Type*} [Semiring R] (width : R) : R :=
  48*(width+1)^2+8*(2*width+3)+budget width+8

open Polynomial in
theorem naturalBudget_eval (width : Polynomial ℕ) (x : ℕ) :
    (naturalBudget width).eval x = naturalBudget (width.eval x) := by
  simp only [naturalBudget,budget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem naturalBudget_mono {a b : ℕ} (width : a ≤ b) : naturalBudget a ≤ naturalBudget b := by
  simp only [naturalBudget,budget,AddressedWordOutput.budget,fuel]
  gcongr

theorem runNat_spec (left right : ℕ) :
    (runNat left right).1 = max left right ∧
      (runNat left right).2 ≤ naturalBudget (left.size+right.size) := by
  let a := BinaryNaturalView.encode left
  let b := BinaryNaturalView.encode right
  let source := input a.1 b.1
  let read := observe (source++[]) (fuel (a.1.length+b.1.length))
  let width := left.size+right.size
  have lengthA : a.1.length = left.size := by simp only [a,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have lengthB : b.1.length = right.size := by simp only [b,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  obtain ⟨found,fee⟩ := observe_spec a.1 b.1 []
  change read.1 = some (output a.1 b.1,[]) at found
  change read.2 ≤ budget (a.1.length+b.1.length) at fee
  rw [lengthA,lengthB] at fee
  change read.2 ≤ budget width at fee
  have framed : source.length+1 = 2*width+3 := by
    simp only [source,input,List.length_append,SelfDelimitedWordProgram.encode_length,lengthA,lengthB,width]
    omega
  have includeA : left.size+1 ≤ width+1 := by dsimp only [width]; omega
  have includeB : right.size+1 ≤ width+1 := by dsimp only [width]; omega
  have paidA : a.2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.encode_paid left).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left includeA 2))
  have paidB : b.2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.encode_paid right).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left includeB 2))
  have produced : value (output a.1 b.1) = max left right := by
    rw [BinaryFractionalGuesses.maximum_value]
    exact congrArg₂ max (BinaryNaturalView.encode_value left) (BinaryNaturalView.encode_value right)
  have len := output_length a.1 b.1
  rw [lengthA,lengthB] at len
  have paidOutput : (BinaryNaturalView.decode (output a.1 b.1)).2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.decode_paid (output a.1 b.1)).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.succ_le_succ len) 2))
  change (decode read (a.2+b.2+8*(source.length+1))).1 = max left right ∧
    (decode read (a.2+b.2+8*(source.length+1))).2 ≤ naturalBudget width
  simp only [decode,found]
  refine ⟨(BinaryNaturalView.decode_value _).trans produced,?_⟩
  rw [framed]
  unfold naturalBudget
  omega

end DirectedFlowCutGap.MachineNaturalMaximum
