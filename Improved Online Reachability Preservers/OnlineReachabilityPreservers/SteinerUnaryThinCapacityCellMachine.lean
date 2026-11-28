import OnlineReachabilityPreservers.SteinerBinaryClippedPowerMachine
import OnlineReachabilityPreservers.SteinerBinaryThinCapacityWork
import OnlineReachabilityPreservers.SteinerUnaryArcQueryMachine
import OnlineReachabilityPreservers.SteinerUnaryLoadAddressMachine

/-! Read the load on one active arc and compute its exact clipped binary capacity. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- An inactive key gets the zero word. An active key uses the stored load and supplied ceiling. -/
def steinerThinCapacityWord {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : List Bool :=
  if arc ∈ active then
    (binaryClippedPowerTwoWithWork (cells[arc.2.val+n*arc.1.val]?.getD []) ceiling).1
  else []

private theorem thinCapacityLookupOutput_injective : Function.Injective encodeSteinerUnaryBitWordLookupOutput := by
  intro a b same
  cases a <;> cases b <;> simp_all [encodeSteinerUnaryBitWordLookupOutput]
  exact (List.map_injective_iff.mpr (fun _ _ eq => Option.some.inj eq)) same

/-- Ordered capacity words agree with the original bit-metered computation, including repeated keys. -/
theorem steinerThinCapacityWord_binary {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (keys : List (Fin n × Fin n)) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (binaryThinCapacityRowsWithWork (binaryEncodeArcs code active) base ceiling cells (binaryEncodeArcs code keys)).1 =
      binaryEncodeCapacityRows code (keys.map fun arc => (arc,steinerThinCapacityWord active cells ceiling arc)) := by
  have injective : Function.Injective code := by
    intro a b same
    exact Fin.ext ((numeric a).symm.trans ((congrArg binaryWordValue same).trans (numeric b)))
  induction keys with
  | nil => rfl
  | cons arc keys ih =>
    let enabled := binaryArcMemWithWork (code arc.1,code arc.2) (binaryEncodeArcs code active)
    let fetched := thinLoadAccessWithBinaryWork cells base (code arc.1) (code arc.2) none
    let capacity := binaryClippedPowerTwoWithWork (fetched.1.1.getD []) ceiling
    have activeFlag : enabled.1 = decide (arc ∈ active) :=
      (binaryArcMemWithWork_spec code injective width bounded arc active).1
    have lookup := steinerUnaryBitWordLookupAnswer_binaryAddress cells base (code arc.1) (code arc.2)
    rw [size,numeric arc.1,numeric arc.2] at lookup
    have raw : cells[arc.2.val+n*arc.1.val]? = fetched.1.1 := thinCapacityLookupOutput_injective lookup
    change ((code arc.1,code arc.2),
      (if enabled.1 then (capacity.1,enabled.2+fetched.2+capacity.2+8) else ([],enabled.2+4)).1)::
      (binaryThinCapacityRowsWithWork (binaryEncodeArcs code active) base ceiling cells (binaryEncodeArcs code keys)).1 = _
    rw [ih,activeFlag]
    by_cases present : arc ∈ active
    · simp only [decide_eq_true present,ite_true,steinerThinCapacityWord,ite_eq_left present,binaryEncodeCapacityRows,
        List.map_cons,capacity,← raw]
    · simp only [decide_eq_false present,Bool.false_eq_true,ite_false,steinerThinCapacityWord,ite_eq_right present,
        binaryEncodeCapacityRows,List.map_cons]

/-- The clipped word is bounded by the ceiling's supplied bit width. -/
theorem steinerThinCapacityWord_length_le {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : (steinerThinCapacityWord active cells ceiling arc).length ≤ ceiling.length := by
  unfold steinerThinCapacityWord
  split
  · exact (binaryClippedPowerTwoWithWork_spec _ ceiling).2.1
  · exact Nat.zero_le _

/-- On a correctly decoded table, the exact word represents the thin clipped capacity. -/
theorem steinerThinCapacityWord_value {n width : ℕ} (table : FinThinLoadTable n) (active : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (arc : Fin n × Fin n) (encoded : EncodesThinLoadTable table cells width) :
    (binaryWordValue (steinerThinCapacityWord active cells ceiling arc) : ℤ) =
      clippedThinArcCapacity active.toFinset table.read (binaryWordValue ceiling) arc := by
  let index := arc.2.val+n*arc.1.val
  have inside : index < table.val.size := table.property.symm ▸ (finProdFinEquiv arc).isLt
  have stored : cells[index]?.map binaryWordValue = some (table.read arc) := by
    rw [← List.getElem?_map,encoded.1,Array.getElem?_toList,Array.getElem?_eq_getElem inside]
    rfl
  have load : binaryWordValue (cells[index]?.getD []) = table.read arc := by
    cases found : cells[index]? with
    | none => rw [found] at stored; contradiction
    | some word =>
      rw [found] at stored
      exact Option.some.inj stored
  have correct := (binaryClippedPowerTwoWithWork_spec (cells[index]?.getD []) ceiling).1
  change binaryWordValue (binaryClippedPowerTwoWithWork (cells[index]?.getD []) ceiling).1 = _ at correct
  rw [load] at correct
  unfold steinerThinCapacityWord clippedThinArcCapacity
  simp only [List.mem_toFinset]
  by_cases enabled : arc ∈ active
  · simp only [ite_eq_left enabled]
    exact_mod_cast correct
  · simp only [enabled,ite_false,binaryWordValue,Nat.cast_zero]

private abbrev ThinCapacityCellSymbol := Option (Option Bool)

private def thinCapacityCellArcQuery {n : ℕ} (active : List (Fin n × Fin n)) (arc : Fin n × Fin n) : SteinerUnaryArcQuery :=
  (steinerUnaryArcValues arc,active.map steinerUnaryArcValues)

private theorem thinCapacityCellArcMember {n : ℕ} (active : List (Fin n × Fin n)) (arc : Fin n × Fin n) :
    steinerUnaryArcValues arc ∈ active.map steinerUnaryArcValues ↔ arc ∈ active := by
  constructor
  · intro present
    obtain ⟨row,here,eq⟩ := List.mem_map.mp present
    have original : row = arc := Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
    simpa only [original] using here
  · intro present
    exact List.mem_map_of_mem present

/-- The two subroutine frames and ceiling use separate outer delimiters. -/
def encodeSteinerUnaryThinCapacityCell {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : List ThinCapacityCellSymbol :=
  (encodeSteinerUnaryArcQuery (thinCapacityCellArcQuery active arc)).map some++none::
    ((encodeSteinerUnaryLoadAddress cells n arc.1.val arc.2.val).map some++none::ceiling.map (some ∘ some))

def steinerUnaryThinCapacityCellAnswer {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : List ThinCapacityCellSymbol :=
  (steinerThinCapacityWord active cells ceiling arc).map (some ∘ some)

private abbrev ThinCellArc := steinerUnaryArcQueryMachine
private abbrev ThinCellLoad := steinerUnaryLoadAddressMachine
private abbrev ThinCellClip := steinerBinaryClippedPowerMachine
private instance : Fintype ThinCellArc.Λ := ThinCellArc.ΛFin
private instance : Fintype ThinCellArc.σ := ThinCellArc.σFin
private instance : Fintype ThinCellLoad.Λ := ThinCellLoad.ΛFin
private instance : Fintype ThinCellLoad.σ := ThinCellLoad.σFin
private instance : Fintype ThinCellClip.Λ := ThinCellClip.ΛFin
private instance : Fintype ThinCellClip.σ := ThinCellClip.σFin

private inductive ThinCellMove where
  | archiveCeiling | feedArc | feedLoad | archiveExponent | feedCeiling | feedExponent
  | dropLoad | dropCeiling
  deriving DecidableEq

private instance : Fintype ThinCellMove where
  elems := {.archiveCeiling,.feedArc,.feedLoad,.archiveExponent,.feedCeiling,.feedExponent,.dropLoad,.dropCeiling}
  complete := by intro part; cases part <;> simp

private inductive ThinCellLabel where
  | field (readLoad : Bool) | move (part : ThinCellMove)
  | inspectActive | inspectLoad | clipDelimiter | finish
  | arc (label : ThinCellArc.Λ) | lookup (label : ThinCellLoad.Λ) | clip (label : ThinCellClip.Λ)
  deriving Fintype

private inductive ThinCellPort where
  | live | arc | load | ceiling
  deriving DecidableEq

private def thinCellSlot : ThinCellPort → Fin 12
  | .live => 0
  | .arc => 9
  | .load => 10
  | .ceiling => 11

private abbrev ThinCellRegister := Option ThinCapacityCellSymbol × ThinCellArc.σ × ThinCellLoad.σ × ThinCellClip.σ
private abbrev ThinCellCode := StackMachineTag.Program (Fin 12) ThinCapacityCellSymbol ThinCellLabel ThinCellRegister

private def thinCellInitial : ThinCellRegister :=
  (none,ThinCellArc.initialState,ThinCellLoad.initialState,ThinCellClip.initialState)

private def thinCellNext (label : ThinCellLabel) : ThinCellCode := load (fun _ => thinCellInitial) (goto fun _ => label)
private def thinCellStop : ThinCellCode := load (fun _ => thinCellInitial) halt
private def thinCellPop (port : ThinCellPort) (rest : ThinCellCode) : ThinCellCode :=
  pop (thinCellSlot port) (fun _ word => (word,ThinCellArc.initialState,ThinCellLoad.initialState,ThinCellClip.initialState)) rest

private def thinCellKeep (port : ThinCellPort) (rest : ThinCellCode) : ThinCellCode :=
  push (thinCellSlot port) (fun r => r.1.getD none) rest

private def thinCellArcStart : ThinCellLabel := .arc ThinCellArc.main
private def thinCellLoadStart : ThinCellLabel := .lookup ThinCellLoad.main
private def thinCellClipStart : ThinCellLabel := .clip ThinCellClip.main

private def thinCellFrom : ThinCellMove → ThinCellPort
  | .archiveCeiling | .archiveExponent => .live
  | .feedArc | .feedExponent => .arc
  | .feedLoad | .dropLoad => .load
  | .feedCeiling | .dropCeiling => .ceiling

private def thinCellTo : ThinCellMove → Option ThinCellPort
  | .archiveCeiling => some .ceiling
  | .archiveExponent => some .arc
  | .feedArc | .feedExponent | .feedLoad | .feedCeiling => some .live
  | .dropLoad | .dropCeiling => none

private def thinCellAfter : ThinCellMove → Option ThinCellLabel
  | .archiveCeiling => some (.move .feedArc)
  | .feedArc => some thinCellArcStart
  | .feedLoad => some thinCellLoadStart
  | .archiveExponent => some (.move .feedCeiling)
  | .feedCeiling => some .clipDelimiter
  | .feedExponent => some thinCellClipStart
  | .dropLoad => some (.move .dropCeiling)
  | .dropCeiling => none

private def thinCellArcTag :
    StackMachineTag (Option Bool) ThinCapacityCellSymbol ThinCellArc.Λ ThinCellLabel ThinCellArc.σ ThinCellRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,r,ThinCellLoad.initialState,ThinCellClip.initialState)
  readRegister r := r.2.1
  writeLabel := .arc
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCellLoadTag :
    StackMachineTag (Option Bool) ThinCapacityCellSymbol ThinCellLoad.Λ ThinCellLabel ThinCellLoad.σ ThinCellRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,ThinCellArc.initialState,r,ThinCellClip.initialState)
  readRegister r := r.2.2.1
  writeLabel := .lookup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCellClipTag :
    StackMachineTag (Option Bool) ThinCapacityCellSymbol ThinCellClip.Λ ThinCellLabel ThinCellClip.σ ThinCellRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,ThinCellArc.initialState,ThinCellLoad.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .clip
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCellSlots {k : ℕ} (upper : k ≤ 9) : Fin k ↪ Fin 12 where
  toFun i := ⟨i.val,(i.isLt.trans_le upper).trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) same)

private def thinCellArcSlots : Fin 4 ↪ Fin 12 := thinCellSlots (by decide)
private def thinCellWideSlots : Fin 9 ↪ Fin 12 := thinCellSlots (by decide)

private def thinCellArcCode : ThinCellLabel →
    StackMachineTag.Program (Fin 4) ThinCapacityCellSymbol ThinCellLabel ThinCellRegister
  | .arc label => thinCellArcTag.returningStatement .inspectActive (ThinCellArc.m label)
  | _ => halt

private def thinCellLoadCode : ThinCellLabel →
    StackMachineTag.Program (Fin 9) ThinCapacityCellSymbol ThinCellLabel ThinCellRegister
  | .lookup label => thinCellLoadTag.returningStatement .inspectLoad (ThinCellLoad.m label)
  | _ => halt

private def thinCellClipCode : ThinCellLabel →
    StackMachineTag.Program (Fin 9) ThinCapacityCellSymbol ThinCellLabel ThinCellRegister
  | .clip label => thinCellClipTag.returningStatement .finish (ThinCellClip.m label)
  | _ => halt

private def thinCellProgram : ThinCellLabel → ThinCellCode
  | .field readLoad => thinCellPop .live <|
      branch (fun r => decide (r.1 = some none))
        (thinCellNext (if readLoad then .move .archiveCeiling else .field true))
        (thinCellKeep (if readLoad then .load else .arc) (thinCellNext (.field readLoad)))
  | .move part => thinCellPop (thinCellFrom part) <|
      let again := thinCellNext (.move part)
      branch (fun r => r.1.isSome) ((thinCellTo part).elim again (fun port => thinCellKeep port again))
        ((thinCellAfter part).elim thinCellStop thinCellNext)
  | .inspectActive => thinCellPop .live <|
      branch (fun r => decide (r.1 = some (some (some true))))
        (thinCellNext (.move .feedLoad)) (thinCellNext (.move .dropLoad))
  | .inspectLoad => thinCellPop .live (thinCellNext (.move .archiveExponent))
  | .clipDelimiter => push (thinCellSlot .live) (fun _ => some none) (thinCellNext (.move .feedExponent))
  | .arc label => StackIndexEmbedding.statement thinCellArcSlots (thinCellArcCode (.arc label))
  | .lookup label => StackIndexEmbedding.statement thinCellWideSlots (thinCellLoadCode (.lookup label))
  | .clip label => StackIndexEmbedding.statement thinCellWideSlots (thinCellClipCode (.clip label))
  | .finish => thinCellStop

/-- Test the active arc, read its binary load, and return the exact clipped capacity word. -/
abbrev steinerUnaryThinCapacityCellMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := ThinCapacityCellSymbol
  Λ := ThinCellLabel
  main := .field false
  σ := ThinCellRegister
  initialState := thinCellInitial
  m := thinCellProgram

private structure ThinCellWords where
  live : List ThinCapacityCellSymbol := []
  arc : List ThinCapacityCellSymbol := []
  load : List ThinCapacityCellSymbol := []
  ceiling : List ThinCapacityCellSymbol := []

private def thinCellGet (words : ThinCellWords) : ThinCellPort → List ThinCapacityCellSymbol
  | .live => words.live
  | .arc => words.arc
  | .load => words.load
  | .ceiling => words.ceiling

private def thinCellPut (words : ThinCellWords) (port : ThinCellPort) (word : List ThinCapacityCellSymbol) : ThinCellWords :=
  match port with
  | .live => {words with live := word}
  | .arc => {words with arc := word}
  | .load => {words with load := word}
  | .ceiling => {words with ceiling := word}

private def thinCellTapes (words : ThinCellWords) (i : Fin 12) : List ThinCapacityCellSymbol :=
  if i = 0 then words.live else if i = 9 then words.arc else if i = 10 then words.load
  else if i = 11 then words.ceiling else []

private def thinCellCfg (label : Option ThinCellLabel) (words : ThinCellWords) : steinerUnaryThinCapacityCellMachine.Cfg :=
  ⟨label,thinCellInitial,thinCellTapes words⟩

private abbrev ThinCellRun (a b : steinerUnaryThinCapacityCellMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinCapacityCellMachine.step a (some b) time

private def thinCellOne {a b : steinerUnaryThinCapacityCellMachine.Cfg}
    (step : steinerUnaryThinCapacityCellMachine.step a = some b) : ThinCellRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinCellThen {a b c : steinerUnaryThinCapacityCellMachine.Cfg} {x y : ℕ}
    (first : ThinCellRun a b x) (second : ThinCellRun b c y) : ThinCellRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinCellWithin {a b : steinerUnaryThinCapacityCellMachine.Cfg} {x y : ℕ}
    (run : ThinCellRun a b x) (fits : x ≤ y) : ThinCellRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinCellRead (words : ThinCellWords) (port : ThinCellPort) :
    thinCellTapes words (thinCellSlot port) = thinCellGet words port := by
  cases port <;> rfl

private theorem thinCellWrite (words : ThinCellWords) (port : ThinCellPort) (data : List ThinCapacityCellSymbol) :
    Function.update (thinCellTapes words) (thinCellSlot port) data = thinCellTapes (thinCellPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinCellGetPut (words : ThinCellWords) (port read : ThinCellPort) (data : List ThinCapacityCellSymbol) :
    thinCellGet (thinCellPut words port data) read = if read = port then data else thinCellGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinCellPutPut (words : ThinCellWords) (port : ThinCellPort) (first second : List ThinCapacityCellSymbol) :
    thinCellPut (thinCellPut words port first) port second = thinCellPut words port second := by
  cases port <;> rfl

private theorem thinCellPutComm (words : ThinCellWords) (source destination : ThinCellPort) (apart : destination ≠ source)
    (rest data : List ThinCapacityCellSymbol) :
    thinCellPut (thinCellPut words source rest) destination data =
      thinCellPut (thinCellPut words destination data) source rest := by
  cases source <;> cases destination <;> first | rfl | exact (apart rfl).elim

private def thinCellPrepend (destination : Option ThinCellPort) (prefixWord : List ThinCapacityCellSymbol)
    (words : ThinCellWords) : ThinCellWords :=
  destination.elim words fun port => thinCellPut words port (prefixWord++thinCellGet words port)

private theorem thinCellPrependEmpty (destination : Option ThinCellPort) (words : ThinCellWords) :
    thinCellPrepend destination [] words = words := by
  cases destination with
  | none => rfl
  | some port => cases port <;> rfl

private theorem thinCellPrependAppend (destination : Option ThinCellPort)
    (first second : List ThinCapacityCellSymbol) (words : ThinCellWords) :
    thinCellPrepend destination first (thinCellPrepend destination second words) =
      thinCellPrepend destination (first++second) words := by
  cases destination with
  | none => rfl
  | some port => simp [thinCellPrepend,thinCellGetPut,thinCellPutPut,List.append_assoc]

private theorem thinCellApart (part : ThinCellMove) : thinCellTo part ≠ some (thinCellFrom part) := by
  cases part <;> decide

private theorem thinCellMoveOne (part : ThinCellMove) (symbol : ThinCapacityCellSymbol) (tail : List ThinCapacityCellSymbol)
    (words : ThinCellWords) :
    steinerUnaryThinCapacityCellMachine.step
      (thinCellCfg (some (.move part)) (thinCellPut words (thinCellFrom part) (symbol::tail))) =
      some (thinCellCfg (some (.move part))
        (thinCellPut (thinCellPrepend (thinCellTo part) [symbol] words) (thinCellFrom part) tail)) := by
  change some (TM2.stepAux (thinCellProgram (.move part)) thinCellInitial
    (thinCellTapes (thinCellPut words (thinCellFrom part) (symbol::tail)))) = _
  simp only [thinCellProgram,thinCellPop,TM2.stepAux,thinCellRead,thinCellGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinCellWrite,thinCellPutPut]
  cases dest : thinCellTo part with
  | none => rfl
  | some port =>
    have apart : port ≠ thinCellFrom part := fun eq => thinCellApart part (dest.trans (congrArg some eq))
    simp only [Option.elim_some,thinCellKeep,TM2.stepAux,thinCellRead,thinCellGetPut,ite_eq_right apart,
      thinCellWrite,thinCellPrepend,List.singleton_append]
    rw [thinCellPutComm words _ _ apart]
    rfl

private theorem thinCellMoveLast (part : ThinCellMove) (words : ThinCellWords) :
    steinerUnaryThinCapacityCellMachine.step
      (thinCellCfg (some (.move part)) (thinCellPut words (thinCellFrom part) [])) =
      some (thinCellCfg (thinCellAfter part) (thinCellPut words (thinCellFrom part) [])) := by
  change some (TM2.stepAux (thinCellProgram (.move part)) thinCellInitial
    (thinCellTapes (thinCellPut words (thinCellFrom part) []))) = _
  simp only [thinCellProgram,thinCellPop,TM2.stepAux,thinCellRead,thinCellGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinCellWrite,thinCellPutPut]
  cases thinCellAfter part <;> rfl

private def thinCellMove (part : ThinCellMove) (word : List ThinCapacityCellSymbol) (words : ThinCellWords) :
    ThinCellRun (thinCellCfg (some (.move part)) (thinCellPut words (thinCellFrom part) word))
      (thinCellCfg (thinCellAfter part) (thinCellPut
        (thinCellPrepend (thinCellTo part) word.reverse words) (thinCellFrom part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinCellPrependEmpty]
    exact thinCellOne (thinCellMoveLast part words)
  | cons symbol word ih =>
    have first := thinCellOne (thinCellMoveOne part symbol word words)
    have all := thinCellThen first (ih (thinCellPrepend (thinCellTo part) [symbol] words))
    rw [thinCellPrependAppend] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinCellInit (word : List ThinCapacityCellSymbol) :
    initList steinerUnaryThinCapacityCellMachine word = thinCellCfg (some (.field false)) {live := word} := by
  apply congrArg (fun stk : Fin 12 → List ThinCapacityCellSymbol =>
    (⟨some (.field false),thinCellInitial,stk⟩ : steinerUnaryThinCapacityCellMachine.Cfg))
  funext i
  simp [steinerUnaryThinCapacityCellMachine,thinCellTapes]

private theorem thinCellHalt (word : List ThinCapacityCellSymbol) :
    haltList steinerUnaryThinCapacityCellMachine word = thinCellCfg none {live := word} := by
  apply congrArg (fun stk : Fin 12 → List ThinCapacityCellSymbol =>
    (⟨none,thinCellInitial,stk⟩ : steinerUnaryThinCapacityCellMachine.Cfg))
  funext i
  simp [steinerUnaryThinCapacityCellMachine,thinCellTapes]

private def thinCellFieldPort (readLoad : Bool) : ThinCellPort := if readLoad then .load else .arc
private def thinCellFieldNext (readLoad : Bool) : ThinCellLabel := if readLoad then .move .archiveCeiling else .field true

private theorem thinCellFieldBit (readLoad : Bool) (symbol : Option Bool) (rest : List ThinCapacityCellSymbol)
    (words : ThinCellWords) :
    steinerUnaryThinCapacityCellMachine.step (thinCellCfg (some (.field readLoad)) {words with live := some symbol::rest}) =
      some (thinCellCfg (some (.field readLoad))
        (thinCellPut {words with live := rest} (thinCellFieldPort readLoad) (some symbol::thinCellGet words (thinCellFieldPort readLoad)))) := by
  cases readLoad <;>
    simp only [FinTM2.step,thinCellCfg,TM2.step,thinCellProgram,thinCellPop,thinCellKeep,thinCellNext,thinCellFieldPort,
      TM2.stepAux,thinCellRead,thinCellGet,List.head?_cons,List.tail_cons,Option.some.injEq,reduceCtorEq,
      decide_false,Bool.cond_false,Bool.false_eq_true,ite_false,ite_true,thinCellWrite] <;> rfl

private theorem thinCellFieldEnd (readLoad : Bool) (rest : List ThinCapacityCellSymbol) (words : ThinCellWords) :
    steinerUnaryThinCapacityCellMachine.step (thinCellCfg (some (.field readLoad)) {words with live := none::rest}) =
      some (thinCellCfg (some (thinCellFieldNext readLoad)) {words with live := rest}) := by
  change some (⟨some (thinCellFieldNext readLoad),thinCellInitial,Function.update
    (thinCellTapes {words with live := none::rest}) (thinCellSlot .live) rest⟩ : steinerUnaryThinCapacityCellMachine.Cfg) = _
  rw [thinCellWrite]
  rfl

private def thinCellField (readLoad : Bool) (data : List (Option Bool)) (rest : List ThinCapacityCellSymbol)
    (words : ThinCellWords) :
    ThinCellRun
      (thinCellCfg (some (.field readLoad)) {words with live := data.map some++none::rest})
      (thinCellCfg (some (thinCellFieldNext readLoad))
        (thinCellPut {words with live := rest} (thinCellFieldPort readLoad)
          ((data.map some).reverse++thinCellGet words (thinCellFieldPort readLoad)))) (data.length+1) := by
  induction data generalizing words with
  | nil => cases readLoad <;> exact thinCellOne (thinCellFieldEnd _ rest words)
  | cons symbol data ih =>
    have step := thinCellOne (thinCellFieldBit readLoad symbol (data.map some++none::rest) words)
    cases readLoad
    · simpa only [thinCellFieldPort,thinCellFieldNext,Bool.false_eq_true,ite_false,thinCellPut,thinCellGet,
        List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
        List.length_cons,Nat.add_comm] using thinCellThen step (ih {words with arc := some symbol::words.arc})
    · simpa only [thinCellFieldPort,thinCellFieldNext,ite_true,thinCellPut,thinCellGet,
        List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
        List.length_cons,Nat.add_comm] using thinCellThen step (ih {words with load := some symbol::words.load})

private def thinCellPrepare (arc lookup : List (Option Bool)) (ceiling : List ThinCapacityCellSymbol) :
    ThinCellRun (initList steinerUnaryThinCapacityCellMachine (arc.map some++none::(lookup.map some++none::ceiling)))
      (thinCellCfg (some thinCellArcStart) {live := arc.map some,load := (lookup.map some).reverse,ceiling := ceiling.reverse})
      (2*arc.length+lookup.length+ceiling.length+4) := by
  let A := (arc.map some).reverse
  let L := (lookup.map some).reverse
  have readArc := thinCellField false arc (lookup.map some++none::ceiling) {}
  have readLoad := thinCellField true lookup ceiling {arc := A}
  have park := thinCellMove .archiveCeiling ceiling {arc := A,load := L}
  have feed := thinCellMove .feedArc A {load := L,ceiling := ceiling.reverse}
  simp only [thinCellFieldPort,thinCellFieldNext,thinCellPut,thinCellGet,Bool.false_eq_true,ite_false,ite_true,
    List.append_nil] at readArc readLoad
  simp only [thinCellFrom,thinCellTo,thinCellAfter,thinCellPut,thinCellGet,thinCellPrepend,Option.elim_some,
    List.append_nil,A,List.reverse_reverse,List.length_reverse,List.length_map] at park feed
  rw [thinCellInit]
  apply thinCellWithin (thinCellThen (thinCellThen (thinCellThen readArc readLoad) park) feed)
  omega

private theorem thinCellInspectActive (enabled : Bool) (lookup ceiling : List ThinCapacityCellSymbol) :
    steinerUnaryThinCapacityCellMachine.step
      (thinCellCfg (some .inspectActive) {live := [some (some enabled)],load := lookup,ceiling := ceiling}) =
      some (thinCellCfg (some (.move (if enabled then .feedLoad else .dropLoad))) {load := lookup,ceiling := ceiling}) := by
  cases enabled <;>
    simp only [FinTM2.step,thinCellCfg,TM2.step,thinCellProgram,thinCellPop,thinCellNext,TM2.stepAux,thinCellRead,
      thinCellGet,List.head?_cons,List.tail_cons,Option.some.injEq,decide_false,decide_true,
      Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true,thinCellWrite] <;> rfl

private def thinCellInactive (lookup ceiling : List ThinCapacityCellSymbol) :
    ThinCellRun (thinCellCfg (some .inspectActive) {live := [some (some false)],load := lookup,ceiling := ceiling})
      (haltList steinerUnaryThinCapacityCellMachine []) (lookup.length+ceiling.length+3) := by
  have flag : ThinCellRun (thinCellCfg (some .inspectActive) {live := [some (some false)],load := lookup,ceiling := ceiling})
      (thinCellCfg (some (.move .dropLoad)) {load := lookup,ceiling := ceiling}) 1 :=
    thinCellOne (thinCellInspectActive false lookup ceiling)
  have discardLoad := thinCellMove .dropLoad lookup {ceiling := ceiling}
  have discardCeiling := thinCellMove .dropCeiling ceiling {}
  rw [thinCellHalt]
  apply thinCellWithin (thinCellThen (thinCellThen flag discardLoad) discardCeiling)
  omega

private def thinCellActive (lookup : List (Option Bool)) (ceiling : List ThinCapacityCellSymbol) :
    ThinCellRun (thinCellCfg (some .inspectActive)
        {live := [some (some true)],load := (lookup.map some).reverse,ceiling := ceiling})
      (thinCellCfg (some thinCellLoadStart) {live := lookup.map some,ceiling := ceiling}) (lookup.length+2) := by
  have flag : ThinCellRun (thinCellCfg (some .inspectActive)
        {live := [some (some true)],load := (lookup.map some).reverse,ceiling := ceiling})
      (thinCellCfg (some (.move .feedLoad)) {load := (lookup.map some).reverse,ceiling := ceiling}) 1 :=
    thinCellOne (thinCellInspectActive true (lookup.map some).reverse ceiling)
  have feed := thinCellMove .feedLoad (lookup.map some).reverse {ceiling := ceiling}
  simp only [thinCellFrom,thinCellTo,thinCellAfter,thinCellPut,thinCellGet,thinCellPrepend,Option.elim_some,
    List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at feed
  apply thinCellWithin (thinCellThen flag feed)
  omega

private def thinCellPrepareClip (stored : Option (List Bool)) (ceiling : List Bool) :
    let exponent := stored.getD []
    ThinCellRun (thinCellCfg (some .inspectLoad)
        {live := (encodeSteinerUnaryBitWordLookupOutput stored).map some,ceiling := (ceiling.map (some ∘ some)).reverse})
      (thinCellCfg (some thinCellClipStart) {live := (encodeSteinerBinaryClippedPower exponent ceiling).map some})
      (2*exponent.length+ceiling.length+5) := by
  let E := (stored.getD []).map (some ∘ some)
  let C := ceiling.map (some ∘ some)
  let marked := (encodeSteinerUnaryBitWordLookupOutput stored).map some
  have markerTail : marked.tail = E := by
    cases stored <;> simp [marked,E,encodeSteinerUnaryBitWordLookupOutput,List.map_map]
  have discardMarker : ThinCellRun (thinCellCfg (some .inspectLoad)
      {live := marked,ceiling := C.reverse})
      (thinCellCfg (some (.move .archiveExponent)) {live := E,ceiling := C.reverse}) 1 := by
    apply thinCellOne
    change some (⟨some (.move .archiveExponent),thinCellInitial,Function.update
      (thinCellTapes {live := marked,ceiling := C.reverse}) (thinCellSlot .live) marked.tail⟩ :
        steinerUnaryThinCapacityCellMachine.Cfg) = _
    rw [markerTail,thinCellWrite]
    rfl
  have park := thinCellMove .archiveExponent E {ceiling := C.reverse}
  have feedCeiling := thinCellMove .feedCeiling C.reverse {arc := E.reverse}
  have delimiter : ThinCellRun (thinCellCfg (some .clipDelimiter) {live := C,arc := E.reverse})
      (thinCellCfg (some (.move .feedExponent)) {live := some none::C,arc := E.reverse}) 1 := by
    apply thinCellOne
    change some (⟨some (.move .feedExponent),thinCellInitial,Function.update
      (thinCellTapes {live := C,arc := E.reverse}) (thinCellSlot .live) (some none::C)⟩ :
        steinerUnaryThinCapacityCellMachine.Cfg) = _
    rw [thinCellWrite]
    rfl
  have feedExponent := thinCellMove .feedExponent E.reverse {live := some none::C}
  simp only [thinCellFrom,thinCellTo,thinCellAfter,thinCellPut,thinCellGet,thinCellPrepend,Option.elim_some,
    List.append_nil,List.reverse_reverse,List.length_reverse] at park feedCeiling feedExponent
  have shape : (encodeSteinerBinaryClippedPower (stored.getD []) ceiling).map some = E++some none::C := by
    change ((stored.getD []).map some++none::ceiling.map some).map some = _
    simp only [E,C,List.map_append,List.map_cons,List.map_map]
  change ThinCellRun _ (thinCellCfg (some thinCellClipStart)
    {live := (encodeSteinerBinaryClippedPower (stored.getD []) ceiling).map some}) _
  rw [shape]
  apply thinCellWithin (thinCellThen (thinCellThen (thinCellThen (thinCellThen discardMarker park) feedCeiling) delimiter) feedExponent)
  simp only [E,C,List.length_map]
  omega

private noncomputable def thinCellMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 12)
    (tag : StackMachineTag (Option Bool) ThinCapacityCellSymbol L ThinCellLabel R ThinCellRegister)
    (returnTo : ThinCellLabel) (held : ThinCellWords) (c : Turing.TM2.Cfg (fun _ : Fin k => Option Bool) L R) :
    steinerUnaryThinCapacityCellMachine.Cfg :=
  StackIndexEmbedding.configuration slot (thinCellTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def thinCellMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 12)
    (tag : StackMachineTag (Option Bool) ThinCapacityCellSymbol L ThinCellLabel R ThinCellRegister)
    (returnTo : ThinCellLabel) (held : ThinCellWords)
    (base : L → StackMachineTag.Program (Fin k) (Option Bool) L R)
    (code : ThinCellLabel → StackMachineTag.Program (Fin k) ThinCapacityCellSymbol ThinCellLabel ThinCellRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, thinCellProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => Option Bool) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ThinCellRun (thinCellMounted slot tag returnTo held a) (thinCellMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => Option Bool) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinCapacityCellMachine.step (thinCellMounted slot tag returnTo held c) =
        some (thinCellMounted slot tag returnTo held d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (thinCellTapes held) (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (thinCellMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinCellHeldBelow (held : ThinCellWords) (emptyLive : held.live = []) (i : Fin 12) (below : i.val < 9) :
    thinCellTapes held i = [] := by
  have apart (j : Fin 12) (above : 9 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinCellTapes,apart 9 (by decide),apart 10 (by decide),apart 11 (by decide),emptyLive]

private theorem thinCellMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 12) (below : ∀ i, (slot i).val < 9)
    (height : Fin k) (word : List ThinCapacityCellSymbol) (held : ThinCellWords) (emptyLive : held.live = [])
    (active : Fin k → List ThinCapacityCellSymbol) (shape : ∀ i, active i = if i = height then word else []) :
    StackIndexEmbedding.tapesAt slot active (thinCellTapes held) = Function.update (thinCellTapes held) (slot height) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = height
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,thinCellHeldBelow held emptyLive _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside height).symm]

private theorem thinCellBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 12) (below : ∀ i, (slot i).val < 9)
    (tag : StackMachineTag (Option Bool) ThinCapacityCellSymbol L ThinCellLabel R ThinCellRegister)
    (write : tag.writeSymbol = some) (returnTo label : ThinCellLabel)
    (held : ThinCellWords) (emptyLive : held.live = []) (port : Fin k) (portLive : slot port = thinCellSlot .live)
    (word : List (Option Bool)) (c : Turing.TM2.Cfg (fun _ : Fin k => Option Bool) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = thinCellInitial)
    (tapesEq : ∀ i, c.stk i = if i = port then word else []) :
    thinCellMounted slot tag returnTo held c = thinCellCfg (some label) {held with live := word.map some} := by
  have shape (i : Fin k) : (c.stk i).map tag.writeSymbol = if i = port then word.map some else [] := by
    rw [tapesEq,write]
    split <;> rfl
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (thinCellTapes held)⟩ :
    steinerUnaryThinCapacityCellMachine.Cfg) = _
  rw [labelEq,registerEq,thinCellMountedTapes slot below port _ held emptyLive _ shape,portLive,thinCellWrite]
  rfl

private noncomputable def thinCellArcRun (lookup ceiling : List ThinCapacityCellSymbol)
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime ThinCellArc input (some output) time) :
    ThinCellRun (thinCellCfg (some thinCellArcStart) {live := input.map some,load := lookup,ceiling := ceiling})
      (thinCellCfg (some .inspectActive) {live := output.map some,load := lookup,ceiling := ceiling}) time := by
  let held : ThinCellWords := {load := lookup,ceiling := ceiling}
  have below (i : Fin 4) : (thinCellArcSlots i).val < 9 := i.isLt.trans_le (by decide)
  have first := thinCellBoundary thinCellArcSlots below thinCellArcTag rfl .inspectActive thinCellArcStart
    held rfl 0 rfl input (initList ThinCellArc input) rfl rfl (fun _ => rfl)
  have last := thinCellBoundary thinCellArcSlots below thinCellArcTag rfl .inspectActive .inspectActive
    held rfl 0 rfl output (haltList ThinCellArc output) rfl rfl (fun _ => rfl)
  have lifted := thinCellMountRun thinCellArcSlots thinCellArcTag .inspectActive held ThinCellArc.m
    thinCellArcCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def thinCellLoadRun (ceiling : List ThinCapacityCellSymbol)
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime ThinCellLoad input (some output) time) :
    ThinCellRun (thinCellCfg (some thinCellLoadStart) {live := input.map some,ceiling := ceiling})
      (thinCellCfg (some .inspectLoad) {live := output.map some,ceiling := ceiling}) time := by
  let held : ThinCellWords := {ceiling := ceiling}
  have below (i : Fin 9) : (thinCellWideSlots i).val < 9 := i.isLt
  have first := thinCellBoundary thinCellWideSlots below thinCellLoadTag rfl .inspectLoad thinCellLoadStart
    held rfl 0 rfl input (initList ThinCellLoad input) rfl rfl (fun _ => rfl)
  have last := thinCellBoundary thinCellWideSlots below thinCellLoadTag rfl .inspectLoad .inspectLoad
    held rfl 0 rfl output (haltList ThinCellLoad output) rfl rfl (fun _ => rfl)
  have lifted := thinCellMountRun thinCellWideSlots thinCellLoadTag .inspectLoad held ThinCellLoad.m
    thinCellLoadCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def thinCellClipRun {input output : List (Option Bool)} {time : ℕ}
    (run : TM2OutputsInTime ThinCellClip input (some output) time) :
    ThinCellRun (thinCellCfg (some thinCellClipStart) {live := input.map some})
      (haltList steinerUnaryThinCapacityCellMachine (output.map some)) (time+1) := by
  have below (i : Fin 9) : (thinCellWideSlots i).val < 9 := i.isLt
  have first := thinCellBoundary thinCellWideSlots below thinCellClipTag rfl .finish thinCellClipStart
    {} rfl 0 rfl input (initList ThinCellClip input) rfl rfl (fun _ => rfl)
  have last := thinCellBoundary thinCellWideSlots below thinCellClipTag rfl .finish .finish
    {} rfl 0 rfl output (haltList ThinCellClip output) rfl rfl (fun _ => rfl)
  have lifted := thinCellMountRun thinCellWideSlots thinCellClipTag .finish {} ThinCellClip.m
    thinCellClipCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [thinCellHalt]
  exact thinCellThen lifted (thinCellOne rfl)

private theorem thinCellEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private theorem thinCellLoadEval (x : ℕ) : steinerUnaryLoadAddressMachine_polytime.time.eval x = steinerUnaryLoadAddressTime x := by
  simp only [steinerUnaryLoadAddressMachine_polytime,steinerUnaryLoadAddressTime,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]

private theorem thinCellClipEval (x : ℕ) : steinerBinaryClippedPowerMachine_polytime.time.eval x = steinerBinaryClippedPowerTime x := by
  simp only [steinerBinaryClippedPowerMachine_polytime,steinerBinaryPowerCandidateMachine_polytime,steinerBinaryClippedPowerTime,
    steinerBinaryPowerCandidateTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

/-- The child clocks and linear frame handling are measured in the original input size. -/
noncomputable def steinerUnaryThinCapacityCellTime (size : ℕ) : ℕ :=
  steinerUnaryLoadAddressTime size+steinerBinaryClippedPowerTime size+5*size+5

/-- An exact native run, including absent arcs and absent load cells. -/
noncomputable def steinerUnaryThinCapacityCellMachine_run {n : ℕ} (active : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (arc : Fin n × Fin n) :
    let input := encodeSteinerUnaryThinCapacityCell active cells ceiling arc
    TM2OutputsInTime steinerUnaryThinCapacityCellMachine input (some (steinerUnaryThinCapacityCellAnswer active cells ceiling arc))
      (steinerUnaryThinCapacityCellTime input.length) := by
  let request := thinCapacityCellArcQuery active arc
  let A := encodeSteinerUnaryArcQuery request
  let L := encodeSteinerUnaryLoadAddress cells n arc.1.val arc.2.val
  let C := ceiling.map (some ∘ some)
  let lookup := (L.map some).reverse
  let I := encodeSteinerUnaryThinCapacityCell active cells ceiling arc
  let X := I.length
  have size : X = A.length+L.length+ceiling.length+2 := by
    change (A.map some++none::(L.map some++none::C)).length = _
    simp only [C,List.length_append,List.length_cons,List.length_map]
    omega
  have lookupSize : lookup.length = L.length := by simp only [lookup,List.length_reverse,List.length_map]
  have ceilingSize : C.length = ceiling.length := by simp only [C,List.length_map]
  have membership : request.1 ∈ request.2 ↔ arc ∈ active := thinCapacityCellArcMember active arc
  have start := thinCellPrepare A L C
  have search := thinCellArcRun lookup C.reverse (steinerUnaryArcQueryMachine_run request)
  change TM2OutputsInTime steinerUnaryThinCapacityCellMachine I (some (steinerUnaryThinCapacityCellAnswer active cells ceiling arc))
    (steinerUnaryThinCapacityCellTime X)
  by_cases present : arc ∈ active
  · simp only [steinerUnaryArcQueryAnswer,decide_eq_true (membership.mpr present),List.map_cons,List.map_nil] at search
    have feedLoad := thinCellActive L C.reverse
    let stored := cells[arc.2.val+n*arc.1.val]?
    let exponent := stored.getD []
    have read := thinCellLoadRun C.reverse (steinerUnaryLoadAddressMachine_run cells n arc.1.val arc.2.val)
    change ThinCellRun (thinCellCfg (some thinCellLoadStart) {live := L.map some,ceiling := C.reverse})
      (thinCellCfg (some .inspectLoad) {live := (encodeSteinerUnaryBitWordLookupOutput stored).map some,ceiling := C.reverse})
      (steinerUnaryLoadAddressTime L.length) at read
    have feedClip := thinCellPrepareClip stored ceiling
    have clip := thinCellClipRun (steinerBinaryClippedPowerMachine_run exponent ceiling)
    let Y := (encodeSteinerBinaryClippedPower exponent ceiling).length
    have exponentFitsOutput : exponent.length ≤ (encodeSteinerUnaryBitWordLookupOutput stored).length := by
      cases same : stored <;> simp [exponent,same,encodeSteinerUnaryBitWordLookupOutput]
    have outputFitsTable := steinerUnaryBitWordLookupAnswer_length_le cells (arc.2.val+n*arc.1.val)
    have tableFits : (encodeSteinerUnaryBitCells cells).length ≤ L.length := by
      simp only [L,encodeSteinerUnaryLoadAddress,encodeSteinerUnaryBitWordLookup,List.length_append,List.length_map,
        List.length_cons,List.length_replicate]
      omega
    have exponentFits := exponentFitsOutput.trans (outputFitsTable.trans tableFits)
    have clippedSize : Y = exponent.length+ceiling.length+1 := by
      change (exponent.map some++none::ceiling.map some).length = _
      simp only [List.length_append,List.length_cons,List.length_map]
      omega
    have loadBound := thinCellEvalMono steinerUnaryLoadAddressMachine_polytime.time (show L.length ≤ X by omega)
    have clipBound := thinCellEvalMono steinerBinaryClippedPowerMachine_polytime.time (show Y ≤ X by omega)
    simp only [thinCellLoadEval] at loadBound
    simp only [thinCellClipEval] at clipBound
    have result := thinCellThen (thinCellThen (thinCellThen (thinCellThen (thinCellThen start search) feedLoad) read) feedClip) clip
    have answer : (steinerBinaryClippedPowerAnswer exponent ceiling).map some =
        steinerUnaryThinCapacityCellAnswer active cells ceiling arc := by
      simp only [steinerBinaryClippedPowerAnswer,List.map_map,steinerUnaryThinCapacityCellAnswer,steinerThinCapacityWord,
        ite_eq_left present,exponent,stored]
    rw [answer] at result
    apply thinCellWithin result
    change 2*A.length+L.length+C.length+4+(3*A.length+1)+(L.length+2)+steinerUnaryLoadAddressTime L.length+
      (2*exponent.length+ceiling.length+5)+(steinerBinaryClippedPowerTime Y+1) ≤ _
    unfold steinerUnaryThinCapacityCellTime
    omega
  · simp only [steinerUnaryArcQueryAnswer,decide_eq_false (mt membership.mp present),List.map_cons,List.map_nil] at search
    have clear := thinCellInactive lookup C.reverse
    simp only [steinerUnaryThinCapacityCellAnswer,steinerThinCapacityWord,ite_eq_right present,List.map_nil]
    apply thinCellWithin (thinCellThen (thinCellThen start search) clear)
    change 2*A.length+L.length+C.length+4+(3*A.length+1)+(lookup.length+C.reverse.length+3) ≤ _
    simp only [List.length_reverse]
    unfold steinerUnaryThinCapacityCellTime
    omega

/-- The same finite program and transition polynomial work for every vertex count. -/
noncomputable def steinerUnaryThinCapacityCellMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) =>
        encodeSteinerUnaryThinCapacityCell input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryThinCapacityCellAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryThinCapacityCellMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryLoadAddressMachine_polytime.time+steinerBinaryClippedPowerMachine_polytime.time+
    Polynomial.C 5*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      thinCellLoadEval,thinCellClipEval,steinerUnaryThinCapacityCellTime] using
      steinerUnaryThinCapacityCellMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
