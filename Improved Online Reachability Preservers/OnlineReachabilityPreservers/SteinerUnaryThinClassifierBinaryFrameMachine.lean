import OnlineReachabilityPreservers.SteinerBinaryClippedThresholdMachine
import OnlineReachabilityPreservers.SteinerUnaryThinClassifierFrameMachine

/-! Feed the native clipped binary threshold to the exact classifier frame assembler. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinBinaryFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinBinaryFrameWord := List ThinBinaryFrameSymbol
private abbrev ThinBinaryFrameFields := Fin 4 → ThinBinaryFrameWord
private abbrev ThinBinaryFrameClip := steinerBinaryClippedThresholdMachine
private abbrev ThinBinaryFrameAssembler := steinerUnaryThinClassifierFrameMachine

private instance : Fintype ThinBinaryFrameClip.Λ := ThinBinaryFrameClip.ΛFin
private instance : Fintype ThinBinaryFrameAssembler.Λ := ThinBinaryFrameAssembler.ΛFin
private instance : Fintype ThinBinaryFrameSymbol := ThinBinaryFrameAssembler.Γk₀Fin

private inductive ThinBinaryFrameLabel where
  | clip (phase : ThinBinaryFrameClip.Λ)
  | assemble (phase : ThinBinaryFrameAssembler.Λ)
  | finish
  deriving Fintype

private abbrev ThinBinaryFrameCode :=
  StackMachineTag.Program (Fin 11) ThinBinaryFrameSymbol ThinBinaryFrameLabel (Option ThinBinaryFrameSymbol)

private def thinBinaryFrameDigit (bit : Bool) : ThinBinaryFrameSymbol := steinerGraphSeedWordSymbol (some bit)

private def thinBinaryFrameReadDigit : ThinBinaryFrameSymbol → Option Bool
  | .inr (.inr (.inr (some bit))) => some bit
  | _ => none

private def thinBinaryFrameTallies (count : ℕ) : ThinBinaryFrameWord :=
  List.replicate count (thinBinaryFrameDigit true)

private def thinBinaryFrameClipSlots : Fin 5 ↪ Fin 11 := ⟨![7,8,3,9,10],by decide⟩
private def thinBinaryFrameAssemblerSlots : Fin 7 ↪ Fin 11 := Fin.castAddEmb 4
private def thinBinaryFrameAssembleEntry : ThinBinaryFrameLabel := .assemble ThinBinaryFrameAssembler.main

private def thinBinaryFrameClipTag :
    StackMachineTag Bool ThinBinaryFrameSymbol ThinBinaryFrameClip.Λ ThinBinaryFrameLabel
      (Option Bool) (Option ThinBinaryFrameSymbol) where
  writeSymbol := thinBinaryFrameDigit
  readSymbol := thinBinaryFrameReadDigit
  writeRegister := Option.map thinBinaryFrameDigit
  readRegister := fun register => register.bind thinBinaryFrameReadDigit
  writeLabel := .clip
  read_written_symbol _ := rfl
  read_written_register register := by cases register <;> rfl

private def thinBinaryFrameAssemblerTag :
    StackMachineTag ThinBinaryFrameSymbol ThinBinaryFrameSymbol ThinBinaryFrameAssembler.Λ ThinBinaryFrameLabel
      (Option ThinBinaryFrameSymbol) (Option ThinBinaryFrameSymbol) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .assemble
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinBinaryFrameProgram : ThinBinaryFrameLabel → ThinBinaryFrameCode
  | .clip phase => StackIndexEmbedding.statement thinBinaryFrameClipSlots
      (thinBinaryFrameClipTag.returningStatement thinBinaryFrameAssembleEntry (ThinBinaryFrameClip.m phase))
  | .assemble phase => StackIndexEmbedding.statement thinBinaryFrameAssemblerSlots
      (thinBinaryFrameAssemblerTag.returningStatement .finish (ThinBinaryFrameAssembler.m phase))
  | .finish => halt

/-- The clipper writes directly to the assembler's threshold tape. -/
abbrev steinerUnaryThinClassifierBinaryFrameMachine : FinTM2 where
  K := Fin 11
  k₀ := 7
  k₁ := 6
  Γ _ := ThinBinaryFrameSymbol
  Λ := ThinBinaryFrameLabel
  σ := Option ThinBinaryFrameSymbol
  main := .clip ThinBinaryFrameClip.main
  initialState := none
  m := thinBinaryFrameProgram

private abbrev ThinBinaryFrameHost := steinerUnaryThinClassifierBinaryFrameMachine
private abbrev ThinBinaryFrameRun (first last : ThinBinaryFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinBinaryFrameHost.step first (some last) ticks

private def thinBinaryFrameTapes (low : Fin 7 → ThinBinaryFrameWord) (bits cap : ThinBinaryFrameWord)
    (port : Fin 11) : ThinBinaryFrameWord :=
  Fin.addCases (m := 7) (n := 4) (motive := fun _ => ThinBinaryFrameWord) low ![bits,[],[],cap] port

private def thinBinaryFrameCfg (label : Option ThinBinaryFrameLabel) (tapes : Fin 11 → ThinBinaryFrameWord) :
    ThinBinaryFrameHost.Cfg := ⟨label,none,tapes⟩

private def thinBinaryFrameFields (fields : ThinBinaryFrameFields) (count : ℕ) : ThinBinaryFrameFields :=
  Function.update fields 3 (thinBinaryFrameTallies count)

/-- The input contains the three cached graph fields, raw cutoff bits, unary cap and suffix. -/
def steinerUnaryThinClassifierBinaryFrameStart (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (cap : ℕ) (carry : List SteinerGraphSeedStartSymbol) : ThinBinaryFrameHost.Cfg :=
  thinBinaryFrameCfg (some ThinBinaryFrameHost.main)
    (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart (thinBinaryFrameFields fields 0) carry).stk
      (bits.map thinBinaryFrameDigit) (thinBinaryFrameTallies cap))

/-- The returned frame, clipped threshold and restored cap are available on their separate tapes. -/
def steinerUnaryThinClassifierBinaryFrameHalted (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (cap : ℕ) (frame : List SteinerGraphSeedStartSymbol) : ThinBinaryFrameHost.Cfg :=
  thinBinaryFrameCfg none
    (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameHalted fields frame).stk [] (thinBinaryFrameTallies cap))

private def thinBinaryFrameThen {first middle last : ThinBinaryFrameHost.Cfg} {x y : ℕ}
    (before : ThinBinaryFrameRun first middle x) (after : ThinBinaryFrameRun middle last y) :
    ThinBinaryFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinBinaryFrameClipMount (fields : ThinBinaryFrameFields)
    (carry : ThinBinaryFrameWord) (input : List Bool) (value cap : ℕ) :
    StackIndexEmbedding.tapesAt thinBinaryFrameClipSlots
      ![input.map thinBinaryFrameDigit,[],thinBinaryFrameTallies value,[],thinBinaryFrameTallies cap]
      (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart fields carry).stk [] []) =
    thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart (thinBinaryFrameFields fields value) carry).stk
      (input.map thinBinaryFrameDigit) (thinBinaryFrameTallies cap) := by
  funext port
  fin_cases port
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 2
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)]
    rfl
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 0
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 1
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 3
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 4

private theorem thinBinaryFrameClipMounted (fields : ThinBinaryFrameFields)
    (carry : ThinBinaryFrameWord) (input : List Bool) (value cap : ℕ)
    (state : ThinBinaryFrameClip.Cfg) (label : ThinBinaryFrameLabel)
    (phase : (thinBinaryFrameClipTag.returningConfiguration thinBinaryFrameAssembleEntry state).l=some label)
    (initial : state.var=none)
    (tapes : state.stk=![input,[],List.replicate value true,[],List.replicate cap true]) :
    StackIndexEmbedding.mountedReturn thinBinaryFrameClipSlots thinBinaryFrameClipTag thinBinaryFrameAssembleEntry
      (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart fields carry).stk [] []) state =
    thinBinaryFrameCfg (some label)
      (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart (thinBinaryFrameFields fields value) carry).stk
        (input.map thinBinaryFrameDigit) (thinBinaryFrameTallies cap)) := by
  change (⟨(thinBinaryFrameClipTag.returningConfiguration thinBinaryFrameAssembleEntry state).l,
    state.var.map thinBinaryFrameDigit,
    StackIndexEmbedding.tapesAt thinBinaryFrameClipSlots (fun i => (state.stk i).map thinBinaryFrameDigit)
      (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart fields carry).stk [] [])⟩ : ThinBinaryFrameHost.Cfg) = _
  rw [phase,initial,tapes]
  have shape : (fun i : Fin 5 => ((![input,[],List.replicate value true,[],List.replicate cap true] :
      Fin 5 → List Bool) i).map thinBinaryFrameDigit) =
      ![input.map thinBinaryFrameDigit,[],thinBinaryFrameTallies value,[],thinBinaryFrameTallies cap] := by
    funext i
    fin_cases i <;> simp [thinBinaryFrameTallies]
  rw [shape,thinBinaryFrameClipMount]
  rfl

private noncomputable def thinBinaryFrameClipRun (fields : ThinBinaryFrameFields) (bits : List Bool)
    (cap : ℕ) (carry : ThinBinaryFrameWord) :
    let clipped := min cap (binaryWordValue bits)
    ThinBinaryFrameRun (steinerUnaryThinClassifierBinaryFrameStart fields bits cap carry)
      (thinBinaryFrameCfg (some thinBinaryFrameAssembleEntry)
        (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart (thinBinaryFrameFields fields clipped) carry).stk
          [] (thinBinaryFrameTallies cap))) ((2*cap+4)*bits.length+2) := by
  intro clipped
  let first := steinerBinaryClippedThresholdStart bits cap
  let last := steinerBinaryClippedThresholdHalted clipped cap
  have run := StackIndexEmbedding.mountedReturn_run thinBinaryFrameClipSlots thinBinaryFrameClipTag
    thinBinaryFrameAssembleEntry (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart fields carry).stk [] [])
    (base := ThinBinaryFrameClip.m) (host := thinBinaryFrameProgram) (fun _ => rfl)
    (steinerBinaryClippedThresholdMachine_run bits cap)
  rw [thinBinaryFrameClipMounted fields carry bits 0 cap first ThinBinaryFrameHost.main rfl rfl rfl,
    thinBinaryFrameClipMounted fields carry [] clipped cap last thinBinaryFrameAssembleEntry rfl rfl rfl] at run
  exact run

private theorem thinBinaryFrameAssemblerMount (active : Fin 7 → ThinBinaryFrameWord)
    (cap : ThinBinaryFrameWord) :
    StackIndexEmbedding.tapesAt thinBinaryFrameAssemblerSlots active (thinBinaryFrameTapes (fun _ => []) [] cap) =
      thinBinaryFrameTapes active [] cap := by
  funext port
  refine Fin.addCases (m := 7) (n := 4) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinBinaryFrameAssemblerSlots active
      (thinBinaryFrameTapes (fun _ => []) [] cap) (thinBinaryFrameAssemblerSlots i) = _
    simp only [StackIndexEmbedding.tapesAt_image,thinBinaryFrameTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinBinaryFrameTapes,Fin.addCases_right]
    · intro j same
      have values := congrArg Fin.val same
      change j.val=7+i.val at values
      omega

private theorem thinBinaryFrameAssemblerMounted (state : ThinBinaryFrameAssembler.Cfg)
    (cap : ThinBinaryFrameWord) (label : ThinBinaryFrameLabel)
    (phase : (thinBinaryFrameAssemblerTag.returningConfiguration .finish state).l=some label)
    (initial : state.var=none) :
    StackIndexEmbedding.mountedReturn thinBinaryFrameAssemblerSlots thinBinaryFrameAssemblerTag
      .finish (thinBinaryFrameTapes (fun _ => []) [] cap) state =
      thinBinaryFrameCfg (some label) (thinBinaryFrameTapes state.stk [] cap) := by
  change (⟨(thinBinaryFrameAssemblerTag.returningConfiguration .finish state).l,state.var,
    StackIndexEmbedding.tapesAt thinBinaryFrameAssemblerSlots (fun i => (state.stk i).map id)
      (thinBinaryFrameTapes (fun _ => []) [] cap)⟩ : ThinBinaryFrameHost.Cfg) = _
  simp only [List.map_id]
  rw [phase,initial,thinBinaryFrameAssemblerMount]
  rfl

private noncomputable def thinBinaryFrameAssembleRun (fields : ThinBinaryFrameFields) (carry output cap : ThinBinaryFrameWord)
    (time : ℕ)
    (run : EvalsToInTime ThinBinaryFrameAssembler.step (steinerUnaryThinClassifierFrameStart fields carry)
      (some (steinerUnaryThinClassifierFrameHalted fields output)) time) :
    ThinBinaryFrameRun
      (thinBinaryFrameCfg (some thinBinaryFrameAssembleEntry)
        (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart fields carry).stk [] cap))
      (thinBinaryFrameCfg (some .finish)
        (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameHalted fields output).stk [] cap)) time := by
  let first := steinerUnaryThinClassifierFrameStart fields carry
  let last := steinerUnaryThinClassifierFrameHalted fields output
  have lifted := StackIndexEmbedding.mountedReturn_run thinBinaryFrameAssemblerSlots thinBinaryFrameAssemblerTag
    .finish (thinBinaryFrameTapes (fun _ => []) [] cap) (base := ThinBinaryFrameAssembler.m)
    (host := thinBinaryFrameProgram) (fun _ => rfl) run
  rw [thinBinaryFrameAssemblerMounted first cap thinBinaryFrameAssembleEntry rfl rfl,
    thinBinaryFrameAssemblerMounted last cap .finish rfl rfl] at lifted
  exact lifted

/-- Starting with the three cached classifier fields, the actual program
clips the raw bit word and uses its live tallies to assemble the query. -/
noncomputable def steinerUnaryThinClassifierBinaryFrameMachine_run
    (fields : Fin 4 → List SteinerGraphSeedStartSymbol) (bits : List Bool) (cap : ℕ)
    (carry : List SteinerGraphSeedStartSymbol) :
    let width := min cap (binaryWordValue bits)
    let ready := thinBinaryFrameFields fields width
    let output := steinerUnaryThinClassifierFrameWord ready carry
    ThinBinaryFrameRun (steinerUnaryThinClassifierBinaryFrameStart fields bits cap carry)
      (steinerUnaryThinClassifierBinaryFrameHalted ready cap output)
      ((2*cap+4)*bits.length+2+
        (3*((ready 0).length+(ready 1).length+(ready 2).length+(ready 3).length)+17)+1) := by
  intro width ready output
  have clip := thinBinaryFrameClipRun fields bits cap carry
  have frame := thinBinaryFrameAssembleRun ready carry output (thinBinaryFrameTallies cap) _
    (steinerUnaryThinClassifierFrameMachine_run ready carry)
  have finish : ThinBinaryFrameRun
      (thinBinaryFrameCfg (some .finish)
        (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameHalted ready output).stk [] (thinBinaryFrameTallies cap)))
      (steinerUnaryThinClassifierBinaryFrameHalted ready cap output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinBinaryFrameThen (thinBinaryFrameThen clip frame) finish


private theorem thinBinaryFrameGraphFields {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (bits : List Bool) :
    thinBinaryFrameFields (steinerUnaryThinClassifierFrameFields graph demand 0) (min n (binaryWordValue bits)) =
      steinerUnaryThinClassifierFrameFields graph demand (binaryWordValue bits) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change thinBinaryFrameTallies (min n (binaryWordValue bits)) =
      thinBinaryFrameTallies (min (binaryWordValue bits) n)
    rw [Nat.min_comm]

/-- The native binary frame uses the exact cutoff from the bit word, keeps
the graph and query fields, and writes the checked classifier input. -/
noncomputable def steinerUnaryThinClassifierBinaryFrameOriginal_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (bits : List Bool) (carry : List SteinerGraphSeedStartSymbol) :
    let fields := steinerUnaryThinClassifierFrameFields graph demand 0
    let threshold := binaryWordValue bits
    let ready := steinerUnaryThinClassifierFrameFields graph demand threshold
    let output := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry
    ThinBinaryFrameRun (steinerUnaryThinClassifierBinaryFrameStart fields bits n carry)
      (steinerUnaryThinClassifierBinaryFrameHalted ready n output)
      ((2*n+4)*bits.length+2+(3*(2*n*(graph.length+n)+4*n+8)+17)+1) := by
  intro fields threshold ready output
  have clip := thinBinaryFrameClipRun fields bits n carry
  change ThinBinaryFrameRun _
    (thinBinaryFrameCfg (some thinBinaryFrameAssembleEntry)
      (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameStart
        (thinBinaryFrameFields (steinerUnaryThinClassifierFrameFields graph demand 0)
          (min n (binaryWordValue bits))) carry).stk [] (thinBinaryFrameTallies n))) _ at clip
  rw [thinBinaryFrameGraphFields graph demand bits] at clip
  have frame := thinBinaryFrameAssembleRun ready carry output (thinBinaryFrameTallies n) _
    (steinerUnaryThinClassifierFrameOriginal_run graph demand threshold carry)
  have finish : ThinBinaryFrameRun
      (thinBinaryFrameCfg (some .finish)
        (thinBinaryFrameTapes (steinerUnaryThinClassifierFrameHalted ready output).stk [] (thinBinaryFrameTallies n)))
      (steinerUnaryThinClassifierBinaryFrameHalted ready n output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinBinaryFrameThen (thinBinaryFrameThen clip frame) finish

/-- The clipped field, completed classifier frame and unary cap have fixed output ports. -/
theorem steinerUnaryThinClassifierBinaryFrameHalted_fields (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (cap : ℕ) (output : List SteinerGraphSeedStartSymbol) :
    let state := steinerUnaryThinClassifierBinaryFrameHalted fields cap output
    state.stk 3=fields 3 ∧ state.stk 6=output ∧
      state.stk 10=List.replicate cap (steinerGraphSeedWordSymbol (some true)) := ⟨rfl,rfl,rfl⟩

end OnlineReachabilityPreservers
