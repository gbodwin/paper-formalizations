import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.InputRationalComparisonProgram
import DirectedFlowCutGap.InputRationalRowComparison
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Run the accepted rational comparison and emit its result directly.
The observation requires no host read of the comparison register or heap. -/
namespace DirectedFlowCutGap.InputRationalComparisonOutput

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open PhysicalCoverAccess (Read)
open InputRationalComparisonProgram (instructions rows)
open BinaryRational (Fraction StoredBounded)

private def label (pc : Fin 221) : Fin 222 := ⟨pc.val,by omega⟩

def program : Program 222 := fun pc =>
  if pc.val = 157 then .emit .r3 221
  else if h : pc.val < 221 then
    ReferenceProgramLabels.instruction label (InputRationalComparisonProgram.program ⟨pc.val,h⟩)
  else .halt

private theorem slots (pc : Fin 221) (live : InputRationalComparisonProgram.program pc ≠ .halt) :
    program (label pc) = ReferenceProgramLabels.instruction label (InputRationalComparisonProgram.program pc) := by
  by_cases last : pc.val = 157
  · have done : pc = 157 := Fin.ext last
    subst pc
    exact (live rfl).elim
  · simp [program,label,last,pc.isLt]

def initial (source : Bits) : BitState 222 := ⟨[],[],⟨[],[],[],[]⟩,[],214,source⟩

private theorem appendRun {s u v : NaturalState 222} {t k : ℕ} {events more : List Event}
    (first : NaturalRun program t s events u) (last : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction first with
  | done _ => simpa using last
  | step head _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_assoc] using
      NaturalRun.step head (ih last)

def comparisonInput (x y : Fraction) : Bits := SourceRowTableProgram.encode (rows x y)

def comparisonEvents (x y : Fraction) : List Event :=
  (comparisonInput x y).map Event.request ++ [Event.emit (BinaryRational.le x y).1]

theorem compare_bit (x y : Fraction) (suffix : Bits) :
    ∃ charge out, Run program (instructions x y+1) charge
        (initial (comparisonInput x y++suffix)) (comparisonEvents x y) out ∧
      out.source = suffix ∧ out.stack = [] ∧ out.pc = 221 ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 222 1 0 (instructions x y+1) := by
  obtain ⟨done,_,_,trace,result,_,_,tape,stack,control,_,_,_⟩ :=
    InputRationalComparisonProgram.run_high x y suffix
  let before := ReferenceProgramLabels.state label done
  let final : NaturalState 222 := {before with pc := 221}
  have beforePc : before.pc = 157 := by
    change label done.pc = 157
    rw [control]
    rfl
  have cell : before.heap[before.registers.d]? = some (.flag (BinaryRational.le x y).1) := result
  have finish : program 157 = .emit .r3 221 := rfl
  have emit : tickNatural program before = some ⟨final,[Event.emit (BinaryRational.le x y).1],0⟩ := by
    simp [tickNatural,beforePc,finish,Registers.get,cell,final]
  have output : NaturalRun program 1 before [Event.emit (BinaryRational.le x y).1] final :=
    NaturalRun.step emit (.done _)
  have ran : NaturalRun program (instructions x y+1) (eraseState (initial (comparisonInput x y++suffix)))
      (comparisonEvents x y) final := appendRun (ReferenceProgramLabels.run label
        InputRationalComparisonProgram.program program slots trace) output
  have stopped : tickNatural program final = none := rfl
  have bounded : (initial (comparisonInput x y++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,executed,erased,halt,paid,unchanged⟩ := terminating_simulation bounded ran stopped
  have source : final.source = suffix := tape
  have frames : final.stack = [] := by simp [final,before,ReferenceProgramLabels.state,stack]
  have physicalFrames : out.stack = [] := by
    have mapped : (eraseState out).stack = [] := (congrArg State.stack erased).trans frames
    simpa [eraseState,State.map] using mapped
  exact ⟨charge,out,executed,unchanged.trans source,physicalFrames,congrArg State.pc erased,halt,paid⟩

def observe (source : Bits) (fuel : ℕ) : Read (Bool × Bits) :=
  match AddressedExecutionReadback.execute program fuel (initial source) with
  | none => (none,4)
  | some finished =>
    let value :=
      if finished.state.pc = 221 then
        match finished.events.getLast? with
        | some (.emit bit) => some (bit,finished.state.source)
        | _ => none
      else none
    (value,finished.operations+4*finished.events.length+8)

def observedBudget (x y : Fraction) : ℕ :=
  completeBound 222 1 0 (instructions x y+1)+8*((comparisonInput x y).length+1)+8*(instructions x y+2)+8

theorem observe_with_fuel (x y : Fraction) (suffix : Bits) (fuel : ℕ) (enough : instructions x y+1 ≤ fuel) :
    let response := observe (comparisonInput x y++suffix) fuel
    response.1 = some ((BinaryRational.le x y).1,suffix) ∧ response.2 ≤ observedBudget x y := by
  obtain ⟨charge,out,run,tape,_,result,halt,paid⟩ := compare_bit x y suffix
  have found := AddressedExecutionReadback.execute_exact run halt fuel enough
  simp only [observe,found]
  rw [ite_eq_left result]
  simp only [comparisonEvents,List.getLast?_append,List.getLast?_singleton,
    tape,List.length_append,List.length_map,List.length_singleton]
  refine ⟨rfl,?_⟩
  unfold observedBudget
  omega

theorem observe_spec (x y : Fraction) (suffix : Bits) :
    let response := observe (comparisonInput x y++suffix) (instructions x y+1)
    response.1 = some ((BinaryRational.le x y).1,suffix) ∧ response.2 ≤ observedBudget x y :=
  observe_with_fuel x y suffix _ le_rfl

def fuelBudget {R : Type*} [Semiring R] (width : R) : R := 512*(4*width+1)^2+1

private theorem instructions_le {x y : Fraction} {width : ℕ} (left : StoredBounded x width) (right : StoredBounded y width) :
    instructions x y+1 ≤ fuelBudget width := by
  have input : RationalComparisonProgram.inputSize x y ≤ 4*width+1 := by
    obtain ⟨a,b⟩ := left
    obtain ⟨c,d⟩ := right
    unfold RationalComparisonProgram.inputSize
    omega
  unfold fuelBudget
  exact Nat.add_le_add_right ((InputRationalComparisonProgram.instructions_bound x y).trans
    (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left input 2))) 1

def budget {R : Type*} [Semiring R] (width : R) : R :=
  let fuel := fuelBudget width
  InputRationalRowComparison.preparationBudget 2 width+
    (366*fuel*(1+2*fuel+1)^2+366*(1+fuel+1)*(fuel+1)+8*(8*width+8)+8*(fuel+1)+8)+4

private theorem observed_le {x y : Fraction} {width : ℕ} (left : StoredBounded x width) (right : StoredBounded y width) :
    let fuel := fuelBudget width
    observedBudget x y ≤ 366*fuel*(1+2*fuel+1)^2+366*(1+fuel+1)*(fuel+1)+8*(8*width+8)+8*(fuel+1)+8 := by
  have steps := instructions_le left right
  have length : (comparisonInput x y).length+1 ≤ 8*width+8 := by
    obtain ⟨a,b⟩ := left
    obtain ⟨c,d⟩ := right
    simp only [comparisonInput,rows,SourceRowTableProgram.encode,List.length_cons,List.length_nil,
      List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  have measured (t : ℕ) : completeBound 222 1 0 t =
      366*t*(1+2*t+1)^2+366*(1+t+1)*(t+1) := by
    simp only [completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
  simp only [observedBudget,measured,show instructions x y+2 = (instructions x y+1)+1 by omega]
  gcongr

/-- The stored widths determine fuel. The reference cross-products occur only in the proof. -/
def compare (width : ℕ) (x y : Fraction) : Read Bool :=
  let wire := InputRationalRowComparison.prepareInputs [x,y] []
  let result := observe wire.1 (fuelBudget width)
  (result.1.map Prod.fst,wire.2+result.2+4)

theorem compare_spec {x y : Fraction} {width : ℕ} (left : StoredBounded x width) (right : StoredBounded y width) :
    (compare width x y).1 = some (BinaryRational.le x y).1 ∧ (compare width x y).2 ≤ budget width := by
  have fields : ∀ f ∈ [x,y], StoredBounded f width := by
    intro f member
    rcases List.mem_cons.mp member with rfl | member
    · exact left
    · obtain rfl := List.mem_singleton.mp member
      exact right
  obtain ⟨packed,prep⟩ := InputRationalRowComparison.prepareInputs_spec [x,y] [] (count:=2)
    (by simp) (by decide) fields (by simp)
  change (InputRationalRowComparison.prepareInputs [x,y] []).1 = comparisonInput x y++[false] at packed
  obtain ⟨result,paid⟩ := observe_with_fuel x y [false] (fuelBudget width) (instructions_le left right)
  have cost := paid.trans (observed_le left right)
  simp only [compare,packed,result,Option.map_some,true_and,budget]
  omega

open Polynomial in
theorem budget_eval (width : Polynomial ℕ) (size : ℕ) :
    (budget width).eval size = budget (width.eval size) := by
  simp only [budget,fuelBudget,InputRationalRowComparison.preparationBudget,eval_add,eval_mul,
    eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.InputRationalComparisonOutput
