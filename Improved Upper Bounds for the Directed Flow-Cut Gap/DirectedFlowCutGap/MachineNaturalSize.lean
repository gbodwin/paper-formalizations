import DirectedFlowCutGap.BinarySizeExecution
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.PhysicalCoverAccess
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.InputAdditionProgram
import DirectedFlowCutGap.ConcreteExpressionProgram

/-! Read a binary natural word, compute its canonical bit length, and emit
the full count on one addressed machine. Padding is accepted at the input
and discarded by the existing size program before counting. -/
namespace DirectedFlowCutGap.MachineNaturalSize

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead

def readLabel (pc : Fin 10) : Fin 63 := ⟨pc.val,by omega⟩
def sizeLabel (pc : Fin 48) : Fin 63 := ⟨10+pc.val,by omega⟩
def emitLabel (pc : Fin 5) : Fin 63 := ⟨58+pc.val,by omega⟩

def program : Program 63 := fun pc =>
  if pc.val = 8 then .move .r0 .r3 (sizeLabel 46)
  else if pc.val = 57 then .move .r0 .r3 (emitLabel 0)
  else if fits : pc.val < 10 then
    ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program ⟨pc.val,fits⟩)
  else if fits : pc.val < 58 then
    ReferenceProgramLabels.instruction sizeLabel (BinarySizeProgram.program ⟨pc.val-10,by omega⟩)
  else
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-58,by omega⟩)

private theorem read_slots (pc : Fin 10) (running : SelfDelimitedWordProgram.program pc ≠ .halt) :
    program (readLabel pc) = ReferenceProgramLabels.instruction readLabel (SelfDelimitedWordProgram.program pc) := by
  fin_cases pc <;> simp_all [program,readLabel,SelfDelimitedWordProgram.program]

private theorem size_slots (pc : Fin 48) (running : BinarySizeProgram.program pc ≠ .halt) :
    program (sizeLabel pc) = ReferenceProgramLabels.instruction sizeLabel (BinarySizeProgram.program pc) := by
  by_cases done : pc.val = 47
  · have equal : pc = 47 := Fin.ext done
    subst pc
    exact (running rfl).elim
  · simp [program,sizeLabel,show 10+pc.val≠8 by omega,show 10+pc.val≠57 by omega,
      show ¬10+pc.val<10 by omega,show 10+pc.val<58 by omega]

private theorem emit_slots (pc : Fin 5) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  simp [program,emitLabel,show 58+pc.val≠8 by omega,show 58+pc.val≠57 by omega,
    show ¬58+pc.val<10 by omega,show ¬58+pc.val<58 by omega]

def initial (source : Bits) : BitState 63 := ⟨[],[],⟨[],[],[],[]⟩,[],readLabel 9,source⟩
abbrev output (word : Bits) : Bits := (BinaryCounters.sizeBits word).1

def steps (word : Bits) : ℕ := (6*word.length+5)+1+(BinarySizeProgram.steps word+1)+1+(4*(output word).length+1)

private def control (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 63) : NaturalState 63 :=
  ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

theorem compute_bit (word suffix : Bits) :
    ∃ charge out, Run program (steps word) charge (initial (SelfDelimitedWordProgram.encode word++suffix))
      (((SelfDelimitedWordProgram.encode word).map Event.request)++(output word).map Event.emit) out ∧
    out.source = suffix ∧ out.stack = [] ∧ out.pc = emitLabel 4 ∧
    (attempt program out).result = none ∧
    charge+(attempt program out).operations ≤ completeBound 63 1 0 (steps word) := by
  obtain ⟨readCells,ptr,extent,read,represented⟩ := InputAdditionProgram.reader_high word suffix [] 0 0 0 0 0 rfl
  let bytes := 3*word.length+2
  have initialRun : NaturalRun program (6*word.length+5)
      (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      ((SelfDelimitedWordProgram.encode word).map Event.request)
      (control readCells bytes 0 0 0 ptr suffix (readLabel 8)) := by
    simpa [control,initial,ReferenceProgramLabels.state,SelfDelimitedWordProgram.state,bytes,eraseState,State.map,
      Registers.map,value] using ReferenceProgramLabels.run readLabel SelfDelimitedWordProgram.program program read_slots read
  obtain ⟨newCells,answer,_,compute,counts⟩ :=
    BinarySizeProgram.size represented bytes 0 0 ptr (by simpa only [List.nil_append] using extent.symm) [] suffix
  have startSize : tickNatural program (control readCells bytes 0 0 0 ptr suffix (readLabel 8)) =
      some ⟨control readCells bytes ptr 0 0 ptr suffix (sizeLabel 46),[],0⟩ := rfl
  have counted : NaturalRun program (BinarySizeProgram.steps word+1)
      (control readCells bytes ptr 0 0 ptr suffix (sizeLabel 46)) []
      (control (readCells++newCells) (bytes+newCells.length) ptr 0 0 answer suffix (sizeLabel 47)) := by
    simpa only [List.nil_append,control,BinarySizeProgram.state,ReferenceProgramLabels.state,List.map_nil] using
      ReferenceProgramLabels.run sizeLabel BinarySizeProgram.program program size_slots compute
  have startEmit : tickNatural program (control (readCells++newCells) (bytes+newCells.length) ptr 0 0 answer suffix (sizeLabel 47)) =
      some ⟨control (readCells++newCells) (bytes+newCells.length) answer 0 0 answer suffix (emitLabel 0),[],0⟩ := rfl
  obtain ⟨tail,last,wordOut,_⟩ := HeapWordEmit.emit counts (bytes+newCells.length) 0 0 answer [] suffix
  let final := control (readCells++newCells) (bytes+newCells.length) tail 0 last answer suffix (emitLabel 4)
  have emitted : NaturalRun program (4*(output word).length+1)
      (control (readCells++newCells) (bytes+newCells.length) answer 0 0 answer suffix (emitLabel 0))
      ((output word).map Event.emit) final := by
    simpa only [List.nil_append,control,final,HeapWordEmit.state,ReferenceProgramLabels.state,List.map_nil] using
      ReferenceProgramLabels.run emitLabel HeapWordEmit.program program (fun pc _ => emit_slots pc) wordOut
  have result := ConcreteExpressionProgram.append_run initialRun
    (ConcreteExpressionProgram.append_run (NaturalRun.step startSize counted) (NaturalRun.step startEmit emitted))
  have ran : NaturalRun program (steps word) (eraseState (initial (SelfDelimitedWordProgram.encode word++suffix)))
      (((SelfDelimitedWordProgram.encode word).map Event.request)++(output word).map Event.emit) final := by
    simpa only [steps,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.nil_append] using result
  have stop : tickNatural program final = none := rfl
  have bounded : (initial (SelfDelimitedWordProgram.encode word++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,halt,paid,source⟩ := terminating_simulation bounded ran stop
  have frames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans rfl
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,run,source,frames,congrArg State.pc erased,halt,paid⟩

theorem output_value (word : Bits) : value (output word) = (value word).size :=
  (BinaryCounters.sizeBits_spec word).1

theorem output_length (word : Bits) : (output word).length ≤ word.length+1 :=
  (BinaryCounters.lengthBits_spec (trim word).1).2.1.trans
    (Nat.add_le_add_right (trim_spec word).2.2.1 1)

def fuel {R : Type*} [Semiring R] (width : R) : R := 48*(width+1)^2

theorem steps_le (word : Bits) : steps word ≤ fuel word.length := by
  have arithmetic := BinarySizeProgram.steps_bound word
  have length := output_length word
  unfold BinarySizeProgram.inputSteps at arithmetic
  unfold steps fuel
  nlinarith

private def emitted : List Event → Bits
  | [] => []
  | .request _ :: rest => emitted rest
  | .emit bit :: rest => bit :: emitted rest

private theorem emitted_trace (requested word : Bits) :
    emitted (requested.map Event.request++word.map Event.emit) = word := by
  induction requested with
  | nil =>
    induction word with
    | nil => rfl
    | cons bit tail ih => simp only [List.map_nil,List.nil_append,List.map_cons,emitted,List.cons.injEq,true_and] at ih ⊢; exact ih
  | cons _ _ ih => exact ih

def observe (source : Bits) (gas : ℕ) : PhysicalCoverAccess.Read (Bits × Bits) :=
  match AddressedExecutionReadback.execute program gas (initial source) with
  | none => (none,4)
  | some done =>
    let value := if done.state.pc = emitLabel 4 then some (emitted done.events,done.state.source) else none
    (value,done.operations+4*done.events.length+8)

def observationBudget {R : Type*} [Semiring R] (width : R) : R :=
  let gas := fuel width
  207*gas*(2+2*gas)^2+207*(2+gas)*(gas+1)+8*(3*width+2)+8*(gas+1)+8

open Polynomial in
theorem observationBudget_eval (width : Polynomial ℕ) (x : ℕ) :
    (observationBudget width).eval x = observationBudget (width.eval x) := by
  simp only [observationBudget,fuel,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem observe_spec (word suffix : Bits) :
    let result := observe (SelfDelimitedWordProgram.encode word++suffix) (fuel word.length)
    result.1 = some (output word,suffix) ∧ result.2 ≤ observationBudget word.length := by
  obtain ⟨charge,out,run,source,_,halted,halt,charged⟩ := compute_bit word suffix
  have terminal := AddressedExecutionReadback.execute_exact run halt (fuel word.length) (steps_le word)
  have sourceWidth := SelfDelimitedWordProgram.encode_length word
  have outputWidth := output_length word
  have gas := steps_le word
  simp only [observe,terminal,halted,ite_true,source,emitted_trace,true_and,List.length_append,List.length_map,sourceWidth]
  let seen := (attempt program out).operations
  let t := steps word
  let size := word.length
  let bits := (output word).length
  change charge+seen+4*(2*size+1+bits)+8*(t+1)+4*(2*size+1+bits)+8 ≤ _
  calc
    _ = charge+seen+8*(2*size+1+bits)+8*(t+1)+8 := by ring
    _ ≤ completeBound 63 1 0 t+8*(2*size+1+bits)+8*(t+1)+8 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right charged _) _) _
    _ ≤ observationBudget size := by
      have bound : 2*size+1+bits ≤ 3*size+2 := by change bits ≤ size+1 at outputWidth; omega
      simp only [observationBudget,completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
      rw [show (63+16+128 : ℕ) = 207 from rfl,show 1+2*t+1 = 2+2*t by omega,show 1+t+1 = 2+t by omega]
      gcongr

private def decodeObservation (seen : PhysicalCoverAccess.Read (Bits × Bits)) (setup : ℕ) : ℕ × ℕ :=
  match seen.1 with
  | none => (0,setup+seen.2+8)
  | some (word,_) =>
    let parsed := BinaryNaturalView.decode word
    (parsed.1,setup+seen.2+parsed.2+8)

/-- Use the numeric entry only for initial binary framing and final decoding.
The width itself is produced by the fixed addressed table. -/
def runNat (n : ℕ) : ℕ × ℕ :=
  let word := BinaryNaturalView.encode n
  let source := SelfDelimitedWordProgram.encode word.1
  let actual := observe (source++[]) (fuel word.1.length)
  decodeObservation actual (word.2+8*(source.length+1))

def naturalBudget {R : Type*} [Semiring R] (width : R) : R :=
  16*(width+1)^2+8*(2*width+2)+observationBudget width+16*(width+2)^2+8

open Polynomial in
theorem naturalBudget_eval (width : Polynomial ℕ) (x : ℕ) :
    (naturalBudget width).eval x = naturalBudget (width.eval x) := by
  simp only [naturalBudget,observationBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem naturalBudget_mono {a b : ℕ} (width : a ≤ b) : naturalBudget a ≤ naturalBudget b := by
  simp only [naturalBudget,observationBudget,fuel]
  gcongr

set_option maxRecDepth 4096 in
theorem runNat_spec (n : ℕ) : (runNat n).1 = n.size ∧ (runNat n).2 ≤ naturalBudget n.size := by
  let word := BinaryNaturalView.encode n
  let source := SelfDelimitedWordProgram.encode word.1
  let actual := observe (source++[]) (fuel word.1.length)
  let setup := word.2+8*(source.length+1)
  obtain ⟨accept,paid⟩ := observe_spec word.1 []
  change actual.1 = some (output word.1,[]) at accept
  change actual.2 ≤ observationBudget word.1.length at paid
  have width : word.1.length = n.size := by
    simp only [word,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have framed : source.length+1 = 2*n.size+2 := by
    simp only [source,SelfDelimitedWordProgram.encode_length,width]
  have opening : word.2 ≤ 16*(n.size+1)^2 := BinaryNaturalView.encode_paid n
  have returned := (output_value word.1).trans (congrArg Nat.size (BinaryNaturalView.encode_value n))
  have span : (output word.1).length+1 ≤ n.size+2 := by
    have p := output_length word.1
    rw [width] at p
    omega
  have close := (BinaryNaturalView.decode_paid (output word.1)).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left span 2))
  rw [width] at paid
  change (decodeObservation actual setup).1 = n.size ∧ (decodeObservation actual setup).2 ≤ naturalBudget n.size
  simp only [decodeObservation,accept]
  refine ⟨(BinaryNaturalView.decode_value _).trans returned,?_⟩
  change word.2+8*(source.length+1)+actual.2+(BinaryNaturalView.decode (output word.1)).2+8 ≤ _
  rw [framed]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right opening _) paid) close) _

end DirectedFlowCutGap.MachineNaturalSize
