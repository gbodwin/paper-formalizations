import OnlineReachabilityPreservers.SteinerUnaryThinCacheFieldsMachine
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Keep the canonical arc keys and convert paired unary sample ranks to the rounding grammar. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinCacheSampleSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinCacheSampleWord := List ThinCacheSampleSymbol
private abbrev ThinCacheSamplePorts := Fin 7
private abbrev ThinCacheSampleConvert := steinerUnaryBinaryWordMachine
private instance : Fintype ThinCacheSampleSymbol := steinerUnaryThinCacheFieldsMachine.Γk₀Fin
private instance : Fintype ThinCacheSampleConvert.Λ := ThinCacheSampleConvert.ΛFin
private instance : Fintype ThinCacheSampleConvert.σ := ThinCacheSampleConvert.σFin
private instance : DecidableEq ThinCacheSampleSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinCacheSampleBit (b : Bool) : ThinCacheSampleSymbol := steinerGraphSeedWordSymbol (some b)
private def thinCacheSampleTally : ThinCacheSampleSymbol := thinCacheSampleBit true
private def thinCacheSampleEnd : ThinCacheSampleSymbol := steinerGraphSeedWordSymbol none
private def thinCacheSampleRowEnd : ThinCacheSampleSymbol := Sum.inr (Sum.inr (Sum.inl false))
private def thinCacheSampleStop : ThinCacheSampleSymbol := steinerSeedIndexFieldEnd true
private def thinCacheSampleBoundary : ThinCacheSampleSymbol := Sum.inl ()
private def thinCacheSampleKey (value : ℕ) : ThinCacheSampleWord := List.replicate value thinCacheSampleTally++[thinCacheSampleEnd]

private inductive ThinCacheSampleLabel where
  | next | key (target : Bool) | readValue | binary (state : ThinCacheSampleConvert.Λ) | emit | rejections
  deriving Fintype

private abbrev ThinCacheSampleRegister := Option ThinCacheSampleSymbol × ThinCacheSampleConvert.σ
private abbrev ThinCacheSampleCode :=
  StackMachineTag.Program ThinCacheSamplePorts ThinCacheSampleSymbol ThinCacheSampleLabel ThinCacheSampleRegister

private def thinCacheSampleInitial : ThinCacheSampleRegister := (none,ThinCacheSampleConvert.initialState)
private def thinCacheSampleRecord (read : Option ThinCacheSampleSymbol) : ThinCacheSampleRegister :=
  (read,ThinCacheSampleConvert.initialState)
private def thinCacheSampleNext (label : ThinCacheSampleLabel) : ThinCacheSampleCode :=
  load (fun _ => thinCacheSampleInitial) (goto fun _ => label)
private def thinCacheSampleEntry : ThinCacheSampleLabel := .binary ThinCacheSampleConvert.main

private def thinCacheSampleReadValue : StackPrefixMove ThinCacheSamplePorts ThinCacheSampleSymbol ThinCacheSampleLabel ThinCacheSampleRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinCacheSampleEnd
  insert := []
  again := .readValue
  after := some thinCacheSampleEntry
  initial := thinCacheSampleInitial
  record := thinCacheSampleRecord
  read := Prod.fst
  read_record _ := rfl

private def thinCacheSampleEmit : StackPrefixMove ThinCacheSamplePorts ThinCacheSampleSymbol ThinCacheSampleLabel ThinCacheSampleRegister where
  source := 4
  destination := 5
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := some .rejections
  initial := thinCacheSampleInitial
  record := thinCacheSampleRecord
  read := Prod.fst
  read_record _ := rfl

private def thinCacheSampleTag : StackMachineTag
    Bool ThinCacheSampleSymbol ThinCacheSampleConvert.Λ ThinCacheSampleLabel ThinCacheSampleConvert.σ ThinCacheSampleRegister where
  writeSymbol := thinCacheSampleBit
  readSymbol
    | .inr (.inr (.inr (some b))) => some b
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .binary
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCacheSampleSlots : Fin 4 ↪ ThinCacheSamplePorts where
  toFun i := ⟨1+i.val,by omega⟩
  inj' := by intro i j same; apply Fin.ext; have := congrArg Fin.val same; dsimp at this; omega

private def thinCacheSampleKeyNext (target : Bool) : ThinCacheSampleLabel := if target then .readValue else .key true

private def thinCacheSampleProgram : ThinCacheSampleLabel → ThinCacheSampleCode
  | .next => peek 0 (fun _ => thinCacheSampleRecord) <|
    branch (fun r => decide (r.1=some thinCacheSampleStop))
      (pop 0 (fun _ _ => thinCacheSampleInitial) halt) (thinCacheSampleNext (.key false))
  | .key target => pop 0 (fun _ => thinCacheSampleRecord) <|
    push 5 (fun r => r.1.getD thinCacheSampleEnd) <|
    push 6 (fun r => r.1.getD thinCacheSampleEnd) <|
    branch (fun r => decide (r.1=some thinCacheSampleEnd))
      (thinCacheSampleNext (thinCacheSampleKeyNext target)) (thinCacheSampleNext (.key target))
  | .readValue => thinCacheSampleReadValue.code
  | .binary state => StackIndexEmbedding.statement thinCacheSampleSlots
    (thinCacheSampleTag.returningStatement .emit (ThinCacheSampleConvert.m state))
  | .emit => thinCacheSampleEmit.code
  | .rejections => pop 0 (fun _ => thinCacheSampleRecord) <|
    branch (fun r => decide (r.1=some thinCacheSampleRowEnd))
      (push 5 (fun _ => thinCacheSampleBoundary) (thinCacheSampleNext .next))
      (thinCacheSampleNext .rejections)

/-- Read the keyed records once, retaining the canonical ordered arc words and exact low-first sample bits. -/
abbrev steinerUnaryThinCacheSamplesMachine : FinTM2 where
  K := ThinCacheSamplePorts
  k₀ := 0
  k₁ := 5
  Γ _ := ThinCacheSampleSymbol
  Λ := ThinCacheSampleLabel
  σ := ThinCacheSampleRegister
  main := .next
  initialState := thinCacheSampleInitial
  m := thinCacheSampleProgram

private abbrev ThinCacheSampleHost := steinerUnaryThinCacheSamplesMachine
private structure ThinCacheSampleData where
  live : ThinCacheSampleWord
  unary : ThinCacheSampleWord := []
  binary : ThinCacheSampleWord := []
  samples : ThinCacheSampleWord := []
  keys : ThinCacheSampleWord := []

private def thinCacheSampleTapes (f : ThinCacheSampleData) : ThinCacheSamplePorts → ThinCacheSampleWord :=
  ![f.live,f.unary,[],[],f.binary,f.samples,f.keys]
private def thinCacheSampleCfg (label : Option ThinCacheSampleLabel) (f : ThinCacheSampleData) : ThinCacheSampleHost.Cfg :=
  ⟨label,thinCacheSampleInitial,thinCacheSampleTapes f⟩
private abbrev ThinCacheSampleRun (before after : ThinCacheSampleHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinCacheSampleHost.step before (some after) ticks

private def thinCacheSampleThen {first middle last : ThinCacheSampleHost.Cfg} {x y : ℕ}
    (before : ThinCacheSampleRun first middle x) (after : ThinCacheSampleRun middle last y) : ThinCacheSampleRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinCacheSampleSetLive (f : ThinCacheSampleData) (word : ThinCacheSampleWord) :
    Function.update (thinCacheSampleTapes f) 0 word=thinCacheSampleTapes {f with live := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinCacheSampleSetUnary (f : ThinCacheSampleData) (word : ThinCacheSampleWord) :
    Function.update (thinCacheSampleTapes f) 1 word=thinCacheSampleTapes {f with unary := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinCacheSampleSetBinary (f : ThinCacheSampleData) (word : ThinCacheSampleWord) :
    Function.update (thinCacheSampleTapes f) 4 word=thinCacheSampleTapes {f with binary := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinCacheSampleSetSamples (f : ThinCacheSampleData) (word : ThinCacheSampleWord) :
    Function.update (thinCacheSampleTapes f) 5 word=thinCacheSampleTapes {f with samples := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinCacheSampleSetKeys (f : ThinCacheSampleData) (word : ThinCacheSampleWord) :
    Function.update (thinCacheSampleTapes f) 6 word=thinCacheSampleTapes {f with keys := word} := by
  funext i; fin_cases i <;> rfl

/-- Start on the paired rows followed by the original arc-field delimiter and untouched tape suffix. -/
def steinerUnaryThinCacheSamplesStart (live : ThinCacheSampleWord) : ThinCacheSampleHost.Cfg :=
  thinCacheSampleCfg (some .next) {live}

/-- Keep the suffix and the two byte-reversed output streams on separate tapes. -/
def steinerUnaryThinCacheSamplesHalted (suffix samples keys : ThinCacheSampleWord) : ThinCacheSampleHost.Cfg :=
  thinCacheSampleCfg none {live := suffix,samples,keys}

private def thinCacheSampleArc (arc : ℕ × ℕ) : ThinCacheSampleWord := (encodeSteinerUnaryArcRows [arc]).map steinerGraphSeedWordSymbol
private def thinCacheSampleRow {m : ℕ} (row : (ℕ × ℕ) × (Fin m × ℕ)) : ThinCacheSampleWord :=
  thinCacheSampleArc row.1++row.2.1.val.bits.map thinCacheSampleBit++[thinCacheSampleBoundary]

/-- Canonical keys retain the cache order and both original endpoint values. -/
def steinerUnaryThinCacheSamplesKeys {m : ℕ} (rows : SteinerArcSeedPairRequest m) : ThinCacheSampleWord :=
  rows.flatMap fun row => thinCacheSampleArc row.1

/-- A sample record uses the exact value of its paired threshold in low-first binary. -/
def steinerUnaryThinCacheSamplesAnswer {m : ℕ} (rows : SteinerArcSeedPairRequest m) : ThinCacheSampleWord :=
  rows.flatMap thinCacheSampleRow

private theorem thinCacheSampleArcShape (arc : ℕ × ℕ) :
    thinCacheSampleArc arc=thinCacheSampleKey arc.1++thinCacheSampleKey arc.2 := by
  rcases arc with ⟨source,target⟩
  simp only [thinCacheSampleArc,thinCacheSampleKey,thinCacheSampleTally,thinCacheSampleBit,thinCacheSampleEnd,
    encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_cons,List.map_nil,
    List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]

private def thinCacheSampleKeyStep (target : Bool) (head : ThinCacheSampleSymbol) (tail samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some (.key target)) {live := head::tail,samples,keys})
      (thinCacheSampleCfg (some (if head=thinCacheSampleEnd then thinCacheSampleKeyNext target else .key target))
        {live := tail,samples := head::samples,keys := head::keys}) 1 := by
  let before : ThinCacheSampleData := {live := head::tail,samples,keys}
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinCacheSampleProgram (.key target)) thinCacheSampleInitial (thinCacheSampleTapes before)) = _
  have opened : thinCacheSampleTapes before 0 = head::tail := rfl
  have samplesAt : thinCacheSampleTapes before 5 = samples := rfl
  have keysAt : thinCacheSampleTapes before 6 = keys := rfl
  by_cases complete : head=thinCacheSampleEnd
  · simp only [thinCacheSampleProgram,TM2.stepAux,opened,List.head?_cons,List.tail_cons,thinCacheSampleRecord,
      Option.getD_some,Option.some.injEq,decide_eq_true complete,Bool.cond_true,thinCacheSampleNext,
      Function.update_of_ne (by decide : (5 : ThinCacheSamplePorts)≠0),
      Function.update_of_ne (by decide : (6 : ThinCacheSamplePorts)≠0),
      Function.update_of_ne (by decide : (6 : ThinCacheSamplePorts)≠5),samplesAt,keysAt,ite_eq_left complete]
    change some (⟨some (thinCacheSampleKeyNext target),thinCacheSampleInitial,Function.update (Function.update
      (Function.update (thinCacheSampleTapes before) 0 tail) 5 (head::samples)) 6 (head::keys)⟩ : ThinCacheSampleHost.Cfg) = _
    rw [thinCacheSampleSetLive,thinCacheSampleSetSamples,thinCacheSampleSetKeys]
    rfl
  · simp only [thinCacheSampleProgram,TM2.stepAux,opened,List.head?_cons,List.tail_cons,thinCacheSampleRecord,
      Option.getD_some,Option.some.injEq,decide_eq_false complete,Bool.cond_false,thinCacheSampleNext,
      Function.update_of_ne (by decide : (5 : ThinCacheSamplePorts)≠0),
      Function.update_of_ne (by decide : (6 : ThinCacheSamplePorts)≠0),
      Function.update_of_ne (by decide : (6 : ThinCacheSamplePorts)≠5),samplesAt,keysAt,ite_eq_right complete]
    change some (⟨some (.key target),thinCacheSampleInitial,Function.update (Function.update
      (Function.update (thinCacheSampleTapes before) 0 tail) 5 (head::samples)) 6 (head::keys)⟩ : ThinCacheSampleHost.Cfg) = _
    rw [thinCacheSampleSetLive,thinCacheSampleSetSamples,thinCacheSampleSetKeys]
    rfl

private def thinCacheSampleKeyRun (target : Bool) (value : ℕ) (tail samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some (.key target)) {live := thinCacheSampleKey value++tail,samples,keys})
      (thinCacheSampleCfg (some (thinCacheSampleKeyNext target))
        {live := tail,samples := (thinCacheSampleKey value).reverse++samples,keys := (thinCacheSampleKey value).reverse++keys})
      (value+1) := by
  induction value generalizing samples keys with
  | zero =>
    simpa [thinCacheSampleKey] using thinCacheSampleKeyStep target thinCacheSampleEnd tail samples keys
  | succ value ih =>
    have taken := thinCacheSampleKeyStep target thinCacheSampleTally (thinCacheSampleKey value++tail) samples keys
    have more := ih (thinCacheSampleTally::samples) (thinCacheSampleTally::keys)
    have different : thinCacheSampleTally≠thinCacheSampleEnd := by decide
    simp only [ite_eq_right different] at taken
    have shape : thinCacheSampleKey value.succ=thinCacheSampleTally::thinCacheSampleKey value := rfl
    simpa only [shape,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc,Nat.succ_eq_add_one] using thinCacheSampleThen taken more

private def thinCacheSampleValueRun (value : ℕ) (live samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some .readValue) {live := thinCacheSampleKey value++live,samples,keys})
      (thinCacheSampleCfg (some thinCacheSampleEntry) {live,unary := List.replicate value thinCacheSampleTally,samples,keys})
      (value+1) := by
  let start : ThinCacheSampleData := {live := thinCacheSampleKey value++live,samples,keys}
  have run := thinCacheSampleReadValue.runUnary (host := thinCacheSampleProgram) rfl thinCacheSampleTally value
    (thinCacheSampleEnd::live) (thinCacheSampleTapes start) (by
      change thinCacheSampleKey value++live=List.replicate value thinCacheSampleTally++thinCacheSampleEnd::live
      simp [thinCacheSampleKey,List.append_assoc]) rfl rfl
  change ThinCacheSampleRun (thinCacheSampleCfg (some .readValue) start)
    ⟨some thinCacheSampleEntry,thinCacheSampleInitial,Function.update (Function.update (thinCacheSampleTapes start)
      1 ([]++(List.replicate value thinCacheSampleTally).reverse++[])) 0 live⟩ _ at run
  simpa only [List.nil_append,List.append_nil,List.reverse_replicate,thinCacheSampleSetUnary,thinCacheSampleSetLive,
    start,thinCacheSampleCfg] using run

private noncomputable def thinCacheSampleConvertRun (value : ℕ) (live samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some thinCacheSampleEntry)
      {live,unary := List.replicate value thinCacheSampleTally,samples,keys})
      (thinCacheSampleCfg (some .emit) {live,binary := value.bits.map thinCacheSampleBit,samples,keys}) (4*value+2) := by
  let base : ThinCacheSampleData := {live,samples,keys}
  let extra := thinCacheSampleTapes base
  have free (slot : Fin 4) : extra (thinCacheSampleSlots slot)=[] := by fin_cases slot <;> rfl
  have opened := StackIndexEmbedding.mountedReturn_mappedSingleton thinCacheSampleSlots thinCacheSampleTag .emit extra free
    (initList ThinCacheSampleConvert (encodeSteinerUnaryProductCount value)) 0 (encodeSteinerUnaryProductCount value)
    thinCacheSampleEntry thinCacheSampleInitial rfl rfl (by intro slot; fin_cases slot <;> rfl)
  have closed := StackIndexEmbedding.mountedReturn_mappedSingleton thinCacheSampleSlots thinCacheSampleTag .emit extra free
    (haltList ThinCacheSampleConvert value.bits) 3 value.bits .emit thinCacheSampleInitial rfl rfl
    (by intro slot; fin_cases slot <;> rfl)
  have run := StackIndexEmbedding.mountedReturn_run thinCacheSampleSlots thinCacheSampleTag .emit extra
    (host := thinCacheSampleProgram) (fun _ => rfl) (steinerUnaryBinaryWordMachine_run value)
  rw [opened,closed] at run
  change ThinCacheSampleRun ⟨some thinCacheSampleEntry,thinCacheSampleInitial,
    Function.update (thinCacheSampleTapes base) 1 ((List.replicate value true).map thinCacheSampleBit)⟩
    ⟨some .emit,thinCacheSampleInitial,Function.update (thinCacheSampleTapes base) 4 (value.bits.map thinCacheSampleBit)⟩ _ at run
  simpa only [List.map_replicate,thinCacheSampleTally,thinCacheSampleSetUnary,thinCacheSampleSetBinary,base,thinCacheSampleCfg] using run

private def thinCacheSampleEmitRun (word live samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some .emit) {live,binary := word,samples,keys})
      (thinCacheSampleCfg (some .rejections) {live,samples := word.reverse++samples,keys}) (word.length+1) := by
  let start : ThinCacheSampleData := {live,binary := word,samples,keys}
  have run := thinCacheSampleEmit.runAll (host := thinCacheSampleProgram) rfl word (thinCacheSampleTapes start) rfl rfl
  change ThinCacheSampleRun (thinCacheSampleCfg (some .emit) start)
    ⟨some .rejections,thinCacheSampleInitial,Function.update (Function.update (thinCacheSampleTapes start)
      5 ([]++word.reverse++samples)) 4 []⟩ _ at run
  simpa only [List.nil_append,thinCacheSampleSetSamples,thinCacheSampleSetBinary,start,thinCacheSampleCfg] using run

private def thinCacheSampleDropRun (rejections : ℕ) (live samples keys : ThinCacheSampleWord) :
    ThinCacheSampleRun (thinCacheSampleCfg (some .rejections)
      {live := List.replicate rejections thinCacheSampleEnd++thinCacheSampleRowEnd::live,samples,keys})
      (thinCacheSampleCfg (some .next) {live,samples := thinCacheSampleBoundary::samples,keys}) (rejections+1) := by
  induction rejections with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let start : ThinCacheSampleData := {live := thinCacheSampleRowEnd::live,samples,keys}
    change some (⟨some .next,thinCacheSampleInitial,Function.update (Function.update (thinCacheSampleTapes start)
      0 live) 5 (thinCacheSampleBoundary::samples)⟩ : ThinCacheSampleHost.Cfg)=_
    rw [thinCacheSampleSetLive,thinCacheSampleSetSamples]
    rfl
  | succ count ih =>
    let rest := List.replicate count thinCacheSampleEnd++thinCacheSampleRowEnd::live
    have one : ThinCacheSampleRun (thinCacheSampleCfg (some .rejections) {live := thinCacheSampleEnd::rest,samples,keys})
        (thinCacheSampleCfg (some .rejections) {live := rest,samples,keys}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      let first : ThinCacheSampleData := {live := thinCacheSampleEnd::rest,samples,keys}
      change some (⟨some .rejections,thinCacheSampleInitial,Function.update (thinCacheSampleTapes first)
        0 rest⟩ : ThinCacheSampleHost.Cfg)=_
      rw [thinCacheSampleSetLive]
      rfl
    simpa only [rest,List.replicate_succ,List.cons_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.succ_eq_add_one] using
      thinCacheSampleThen one ih

private noncomputable def thinCacheSampleOne {m : ℕ} (row : (ℕ × ℕ) × (Fin m × ℕ)) (tail samples keys : ThinCacheSampleWord) :
    let input := encodeSteinerUnaryArcSeedPairedRows [row]
    ThinCacheSampleRun (thinCacheSampleCfg (some .next) {live := input++tail,samples,keys})
      (thinCacheSampleCfg (some .next)
        {live := tail,samples := (thinCacheSampleRow row).reverse++samples,keys := (thinCacheSampleArc row.1).reverse++keys})
      (6*input.length) := by
  rcases row with ⟨⟨source,target⟩,value,rejections⟩
  intro input
  let left := thinCacheSampleKey source
  let right := thinCacheSampleKey target
  let rank := thinCacheSampleKey value.val
  let rejected := List.replicate rejections thinCacheSampleEnd++[thinCacheSampleRowEnd]
  let rest := rejected++tail
  let word := value.val.bits.map thinCacheSampleBit
  have inputShape : input=left++(right++(rank++rejected)) := by
    simp only [input,encodeSteinerUnaryArcSeedPairedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change thinCacheSampleArc (source,target)++encodeSteinerSeedIndexUnaryField [(value,rejections)]=_
    rw [thinCacheSampleArcShape]
    simp only [left,right,rank,rejected,thinCacheSampleKey,encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.cons_append]
    rfl
  have gate : ThinCacheSampleRun (thinCacheSampleCfg (some .next) {live := left++(right++(rank++rest)),samples,keys})
      (thinCacheSampleCfg (some (.key false)) {live := left++(right++(rank++rest)),samples,keys}) 1 := by
    cases source <;> exact ⟨⟨1,rfl⟩,le_rfl⟩
  have first := thinCacheSampleKeyRun false source (right++(rank++rest)) samples keys
  have second := thinCacheSampleKeyRun true target (rank++rest) (left.reverse++samples) (left.reverse++keys)
  have move := thinCacheSampleValueRun value.val rest (right.reverse++(left.reverse++samples)) (right.reverse++(left.reverse++keys))
  have convert := thinCacheSampleConvertRun value.val rest (right.reverse++(left.reverse++samples)) (right.reverse++(left.reverse++keys))
  have emit := thinCacheSampleEmitRun word rest (right.reverse++(left.reverse++samples)) (right.reverse++(left.reverse++keys))
  have drop := thinCacheSampleDropRun rejections tail (word.reverse++(right.reverse++(left.reverse++samples)))
    (right.reverse++(left.reverse++keys))
  change ThinCacheSampleRun (thinCacheSampleCfg (some .rejections)
    {live := List.replicate rejections thinCacheSampleEnd++thinCacheSampleRowEnd::tail,
      samples := word.reverse++(right.reverse++(left.reverse++samples)),keys := right.reverse++(left.reverse++keys)}) _ _ at drop
  have restShape : List.replicate rejections thinCacheSampleEnd++thinCacheSampleRowEnd::tail=rest := by
    simp [rest,rejected,List.append_assoc]
  rw [restShape] at drop
  have all := thinCacheSampleThen (thinCacheSampleThen (thinCacheSampleThen
    (thinCacheSampleThen (thinCacheSampleThen (thinCacheSampleThen gate first) second) move) convert) emit) drop
  have liveShape : input++tail=left++(right++(rank++rest)) := by
    rw [inputShape]
    simp only [rest,List.append_assoc]
  have sampleShape : (thinCacheSampleRow ((source,target),value,rejections)).reverse++samples =
      thinCacheSampleBoundary::(word.reverse++(right.reverse++(left.reverse++samples))) := by
    simp only [thinCacheSampleRow,thinCacheSampleArcShape,List.reverse_append,List.reverse_singleton,List.append_assoc,
      List.cons_append,List.nil_append,left,right,word]
  have keyShape : (thinCacheSampleArc (source,target)).reverse++keys=right.reverse++(left.reverse++keys) := by
    simp only [thinCacheSampleArcShape,List.reverse_append,List.append_assoc,left,right]
  rw [liveShape,sampleShape,keyShape]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have bits : word.length≤value.val := by
    change (value.val.bits.map thinCacheSampleBit).length≤value.val
    rw [List.length_map,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have length : input.length=source+target+value.val+rejections+4 := by
    rw [inputShape]
    simp only [left,right,rank,rejected,thinCacheSampleKey,List.length_append,List.length_replicate,List.length_singleton]
    omega
  omega

private noncomputable def thinCacheSampleRunFrom {m : ℕ} (rows : SteinerArcSeedPairRequest m) (tail samples keys : ThinCacheSampleWord) :
    let input := encodeSteinerUnaryArcSeedPairedRows rows
    ThinCacheSampleRun (thinCacheSampleCfg (some .next) {live := input++thinCacheSampleStop::tail,samples,keys})
      (steinerUnaryThinCacheSamplesHalted tail ((steinerUnaryThinCacheSamplesAnswer rows).reverse++samples)
        ((steinerUnaryThinCacheSamplesKeys rows).reverse++keys)) (6*input.length+1) := by
  induction rows generalizing samples keys with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let frame : ThinCacheSampleData := {live := thinCacheSampleStop::tail,samples,keys}
    change some (⟨none,thinCacheSampleInitial,Function.update (thinCacheSampleTapes frame) 0 tail⟩ : ThinCacheSampleHost.Cfg)=_
    rw [thinCacheSampleSetLive]
    rfl
  | cons row rows ih =>
    intro input
    let contents := encodeSteinerUnaryArcSeedPairedRows rows
    let next := encodeSteinerUnaryArcSeedPairedRows [row]
    have inOrder : input=next++contents := by
      simp only [input,next,contents,encodeSteinerUnaryArcSeedPairedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have first := thinCacheSampleOne row (contents++thinCacheSampleStop::tail) samples keys
    have later := ih ((thinCacheSampleRow row).reverse++samples) ((thinCacheSampleArc row.1).reverse++keys)
    have run := thinCacheSampleThen first later
    rw [inOrder,List.append_assoc]
    simp only [List.length_append,Nat.mul_add,steinerUnaryThinCacheSamplesAnswer,steinerUnaryThinCacheSamplesKeys,
      List.flatMap_cons,List.reverse_append,List.append_assoc]
    simpa only [Nat.add_assoc,next,contents,steinerUnaryThinCacheSamplesAnswer,steinerUnaryThinCacheSamplesKeys] using run

/-- Return the exact key and binary sample streams in linear time, with the two saved tape suffixes still live. -/
noncomputable def steinerUnaryThinCacheSamplesMachine_run {m : ℕ} (rows : SteinerArcSeedPairRequest m) (suffix : ThinCacheSampleWord) :
    let input := encodeSteinerUnaryArcSeedPairedRows rows
    ThinCacheSampleRun (steinerUnaryThinCacheSamplesStart (input++thinCacheSampleStop::suffix))
      (steinerUnaryThinCacheSamplesHalted suffix (steinerUnaryThinCacheSamplesAnswer rows).reverse
        (steinerUnaryThinCacheSamplesKeys rows).reverse) (6*input.length+1) := by
  intro input
  have run := thinCacheSampleRunFrom rows suffix [] []
  simpa only [List.append_nil,steinerUnaryThinCacheSamplesStart] using run

/-- The sample rows used by the prepared rounding proof in the original canonical arc order. -/
def steinerUnaryThinCacheCanonicalSamples {n : ℕ} (graph : Arcs (Fin n)) (records : Fin graph.card → Fin graph.card × ℕ) :
    List (BinaryThinThresholdRow n) :=
  List.ofFn fun i =>
    let arc := ((steinerArcIndex graph).symm i).val
    ⟨arc,(arc.1.val.bits,arc.2.val.bits),(records i).1.val.bits⟩

/-- Decoding any emitted sample recovers exactly its original arc and threshold rank. -/
theorem steinerUnaryThinCacheCanonicalSamples_reference {n : ℕ} (graph : Arcs (Fin n))
    (records : Fin graph.card → Fin graph.card × ℕ) :
    (steinerUnaryThinCacheCanonicalSamples graph records).map BinaryThinThresholdRow.reference =
      List.ofFn (fun i => (((steinerArcIndex graph).symm i).val,(records i).1.val)) := by
  simp [steinerUnaryThinCacheCanonicalSamples,List.map_ofFn,Function.comp_def,BinaryThinThresholdRow.reference,
    steinerUnaryBinaryWord_value]

/-- The live canonical cache output is the rounding worker's exact ordered sample stream. -/
theorem steinerUnaryThinCacheSamplesAnswer_canonical {n : ℕ} (graph : Arcs (Fin n))
    (records : Fin graph.card → Fin graph.card × ℕ) :
    steinerUnaryThinCacheSamplesAnswer (steinerUnaryCanonicalArcSeedPairRequest graph records) =
      encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinCacheCanonicalSamples graph records) := by
  simp only [steinerUnaryCanonicalArcSeedPairRequest,steinerCanonicalArcSeedRows_ofFn,List.map_ofFn,Function.comp_def,
    steinerUnaryThinCacheSamplesAnswer,encodeSteinerUnaryThinRoundingSampleStream,steinerUnaryThinCacheCanonicalSamples,
    List.flatMap_def]
  apply congrArg (fun rowWords => (List.ofFn rowWords).flatten)
  funext i
  simp [thinCacheSampleRow,thinCacheSampleArc,encodeSteinerUnaryThinRoundingSample,encodeSteinerUnaryCutRowStream,
    thinCacheSampleBoundary,List.append_assoc]
  exact ⟨rfl,rfl⟩

private theorem thinCacheSampleKeys_serialized {m : ℕ} (rows : SteinerArcSeedPairRequest m) :
    steinerUnaryThinCacheSamplesKeys rows = (encodeSteinerUnaryArcRows (rows.map Prod.fst)).map steinerGraphSeedWordSymbol := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change thinCacheSampleArc row.1++steinerUnaryThinCacheSamplesKeys rows =
      (encodeSteinerUnaryArcRows ([row.1]++rows.map Prod.fst)).map steinerGraphSeedWordSymbol
    rw [ih,encodeSteinerUnaryArcRows_append,List.map_append]
    rfl

/-- The copied bare keys are exactly the graph arcs in canonical rank order. -/
theorem steinerUnaryThinCacheSamplesKeys_canonical {n : ℕ} (graph : Arcs (Fin n))
    (records : Fin graph.card → Fin graph.card × ℕ) :
    steinerUnaryThinCacheSamplesKeys (steinerUnaryCanonicalArcSeedPairRequest graph records) =
      encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph) := by
  have paired : (steinerCanonicalArcSeedRows graph (List.ofFn records)).map Prod.fst = steinerPresentArcQueries graph := by
    unfold steinerCanonicalArcSeedRows
    apply List.map_fst_zip
    simp only [steinerPresentArcQueries_length,List.length_ofFn,le_refl]
  have keys : (steinerUnaryCanonicalArcSeedPairRequest graph records).map Prod.fst =
      (steinerPresentArcQueries graph).map steinerUnaryArcValues := by
    have mapped := congrArg (List.map steinerUnaryArcValues) paired
    simpa only [steinerUnaryCanonicalArcSeedPairRequest,List.map_map,Function.comp_def] using mapped
  rw [thinCacheSampleKeys_serialized,keys]
  rfl

theorem steinerUnaryThinCacheSamplesStart_stk (live : ThinCacheSampleWord) :
    (steinerUnaryThinCacheSamplesStart live).stk = ![live,[],[],[],[],[],[]] := rfl

theorem steinerUnaryThinCacheSamplesHalted_stk (suffix samples keys : ThinCacheSampleWord) :
    (steinerUnaryThinCacheSamplesHalted suffix samples keys).stk = ![suffix,[],[],[],[],samples,keys] := rfl

end OnlineReachabilityPreservers
