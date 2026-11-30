import DirectedFlowCutGap.AddressedCompactCellRead
import DirectedFlowCutGap.AddressedCompactAllocation

/-! Keep the addressed heap and its charge prefixes live through nested cache
operations. Freezing preserves the complete physical state and charged result. -/
namespace DirectedFlowCutGap.AddressedCompactRetainedAccess

open BinaryArithmetic ImmutableReferenceSimulation
open CachedReferenceExecution (FastState)
open AddressedExecutionReadback (RetainedExecution RetainedRead readRetained readRetained_eq
  executeRetained executeFromCache executeFromCache_eq)

private abbrev Physical := FastState 244

private def query (prior : Physical) (key : Bits) : Option (RetainedRead 244) :=
  let width := prior.store.cells.size
  (readRetained width prior .r1 key).map fun got => {got with operations:=got.operations+4*width+6}

private theorem query_eq (prior : Physical) (key : Bits) :
    (query prior key).map RetainedRead.freeze=AddressedCompactReadback.query prior.freeze key := by
  unfold query AddressedCompactReadback.query
  dsimp only
  rw [show prior.freeze.heap.length=prior.store.cells.size from Array.length_toList]
  rw [← readRetained_eq]
  simp only [Option.map_map]
  rfl

structure CellResult where
  state : Physical
  cell : Option (Cell Bits)
  operations : ℕ

def CellResult.freeze (r : CellResult) : AddressedCompactCellRead.Result :=
  ⟨r.state.freeze,r.cell,r.operations⟩

def readCell (prior : Physical) (base length index : Bits) : Option CellResult :=
  let valid := BinaryArithmetic.compare index length
  if valid.less then
    let key := AddressedCompactCellRead.cellKey base index
    (query prior key.1).map fun got =>
      let start := valid.steps+key.2+got.operations+8
      match got.payload with
      | none => ⟨got.state,none,start⟩
      | some word =>
        let result := AddressedCachedCellRead.decode word
        ⟨got.state,result.1,start+result.2⟩
  else some ⟨prior,none,valid.steps+8⟩

theorem readCell_eq (prior : Physical) (base length index : Bits) :
    (readCell prior base length index).map CellResult.freeze=AddressedCompactCellRead.read prior.freeze base length index := by
  unfold readCell AddressedCompactCellRead.read
  dsimp only
  split
  · rw [← query_eq]
    simp only [Option.map_map]
    congr 1
    funext got
    rcases got with ⟨payload,state,paid⟩
    cases payload <;> rfl
  · rfl

private def extentStart (prior : Physical) : FastState 5 :=
  ⟨prior.store,prior.next,⟨prior.registers.d,[],[],[]⟩,[],0,prior.source⟩

private def readExtent (prior : Physical) : Option (Bits × ℕ) :=
  let width := prior.store.cells.size
  match executeRetained HeapWordEmit.program (4*width+1) (extentStart prior) with
  | none => none
  | some got =>
    if got.state.pc=4 then
      some (got.events.filterMap (fun event => match event with | .emit bit => some bit | .request _ => none),
        got.operations+4*got.events.length+4*width+16)
    else none

private theorem readExtent_eq (prior : Physical) : readExtent prior=AddressedRetainedExtent.read prior.freeze := by
  have width : prior.freeze.heap.length=prior.store.cells.size := Array.length_toList
  have exactRun := executeFromCache_eq HeapWordEmit.program (4*prior.store.cells.size+1) (extentStart prior)
  change (executeRetained HeapWordEmit.program _ _).map RetainedExecution.freeze =
    AddressedExecutionReadback.execute HeapWordEmit.program _ (AddressedRetainedExtent.input prior.freeze) at exactRun
  unfold readExtent AddressedRetainedExtent.read
  dsimp only
  rw [width,← exactRun]
  cases executeRetained HeapWordEmit.program (4*prior.store.cells.size+1) (extentStart prior) <;> rfl

private structure Operands where
  state : Physical
  extent : Bits
  payload : Bits
  address : Bits
  operations : ℕ

private def Operands.freeze (r : Operands) : AddressedCompactReadback.Operands :=
  ⟨r.state.freeze,r.extent,r.payload,r.address,r.operations⟩

private def readOperands (prior : Physical) (length : Bits) : Option Operands :=
  (readExtent prior).bind fun (extent,meter) =>
    let zero := isZero length
    if zero.1 then
      some ⟨prior,extent,[],[],meter+zero.2+8⟩
    else
      let addressKey := predecessor extent
      let payloadKey := predecessor addressKey.1
      (query prior payloadKey.1).bind fun payloadWord =>
        payloadWord.payload.bind fun payload =>
          (query payloadWord.state addressKey.1).bind fun addressWord =>
            addressWord.payload.map fun address =>
              ⟨addressWord.state,extent,payload,address,
                meter+zero.2+addressKey.2+payloadKey.2+payloadWord.operations+addressWord.operations+16⟩

private theorem readOperands_eq (prior : Physical) (length : Bits) :
    (readOperands prior length).map Operands.freeze=AddressedCompactReadback.readOperands prior.freeze length := by
  unfold readOperands AddressedCompactReadback.readOperands
  rw [readExtent_eq]
  cases found : AddressedRetainedExtent.read prior.freeze with
  | none => rfl
  | some retained =>
    obtain ⟨extent,meter⟩ := retained
    by_cases zero : (isZero length).1=true
    · simp only [Option.bind_some,zero,ite_true,Option.map_some,Operands.freeze]
    · let addressKey := predecessor extent
      let payloadKey := predecessor addressKey.1
      simp only [Option.bind_some,ite_eq_right zero]
      rw [← query_eq]
      change ((query prior payloadKey.1).bind _).map Operands.freeze=
        ((query prior payloadKey.1).map RetainedRead.freeze).bind _
      cases got : query prior payloadKey.1 with
      | none => rfl
      | some payloadWord =>
        simp only [Option.bind_some,Option.map_some]
        cases payload : payloadWord.payload with
        | none => simp only [RetainedRead.freeze,payload,Option.bind_none,Option.map_none]
        | some digits =>
          simp only [RetainedRead.freeze,payload,Option.bind_some]
          rw [← query_eq]
          change ((query payloadWord.state addressKey.1).bind _).map Operands.freeze=
            ((query payloadWord.state addressKey.1).map RetainedRead.freeze).bind _
          cases second : query payloadWord.state addressKey.1 with
          | none => rfl
          | some addressWord =>
            simp only [Option.bind_some,Option.map_some,RetainedRead.freeze]
            cases addressWord.payload <;> rfl

structure WriteResult where
  state : Physical
  operations : ℕ

def WriteResult.freeze (r : WriteResult) : AddressedCompactAppend.Result := ⟨r.state.freeze,r.operations⟩

private def run (prior : Physical) (extent length payload address : Bits) (cell : Cell Bits) : Option WriteResult :=
  let script := AddressedCompactAppend.plan extent length payload address cell
  let start := AddressedArrayContinuation.prepareRetained prior script
  let fuel := AddressedCachedAllocation.fuelPlan extent script
  (executeRetained PayloadTrieReserveCommandProgram.program fuel.1 start.1).bind fun out =>
    if out.state.pc=137 then some ⟨out.state,script.work+start.2+fuel.2+out.operations+12⟩ else none

private theorem run_eq (prior : Physical) (extent length payload address : Bits) (cell : Cell Bits) :
    (run prior extent length payload address cell).map WriteResult.freeze=
      AddressedCompactAppend.run prior.freeze extent length payload address cell := by
  let script := AddressedCompactAppend.plan extent length payload address cell
  let start := AddressedArrayContinuation.prepareRetained prior script
  let fuel := AddressedCachedAllocation.fuelPlan extent script
  have ready := AddressedArrayContinuation.prepareRetained_eq prior script
  change (start.1.freeze,start.2)=AddressedArrayContinuation.prepare prior.freeze script at ready
  have state : start.1.freeze=(AddressedArrayContinuation.prepare prior.freeze script).1 := congrArg Prod.fst ready
  have setup : start.2=(AddressedArrayContinuation.prepare prior.freeze script).2 := congrArg Prod.snd ready
  have exactRun := executeFromCache_eq PayloadTrieReserveCommandProgram.program fuel.1 start.1
  change (executeRetained PayloadTrieReserveCommandProgram.program fuel.1 start.1).map RetainedExecution.freeze=
    AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program fuel.1 start.1.freeze at exactRun
  rw [state] at exactRun
  unfold run AddressedCompactAppend.run
  dsimp only
  change ((executeRetained PayloadTrieReserveCommandProgram.program fuel.1 start.1).bind _).map WriteResult.freeze=
    _
  rw [← exactRun,← setup]
  cases executeRetained PayloadTrieReserveCommandProgram.program fuel.1 start.1 with
  | none => rfl
  | some out =>
    by_cases last : out.state.pc=137
    · simp [AddressedCompactAppend.finishRun,RetainedExecution.freeze,FastState.freeze,WriteResult.freeze,last,start,script]
    · simp [AddressedCompactAppend.finishRun,RetainedExecution.freeze,FastState.freeze,last]

def append (prior : Physical) (length : Bits) (cell : Cell Bits) : Option WriteResult :=
  (readOperands prior length).bind fun got =>
    (run got.state got.extent length got.payload got.address cell).map fun finished =>
      {finished with operations := got.operations+finished.operations+8}

theorem append_eq (prior : Physical) (length : Bits) (cell : Cell Bits) :
    (append prior length cell).map WriteResult.freeze=AddressedCompactAllocation.append prior.freeze length cell := by
  unfold append AddressedCompactAllocation.append
  rw [← readOperands_eq]
  cases readOperands prior length with
  | none => rfl
  | some got =>
    simp only [Option.bind_some,Option.map_some,Operands.freeze]
    rw [← run_eq]
    simp only [Option.map_map]
    rfl

end DirectedFlowCutGap.AddressedCompactRetainedAccess
