import OnlineReachabilityPreservers.SteinerUnaryReverseCutRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRequestEncodingMachine

/-! Turn the newest-first original history into chronological service rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinRowsEncode := steinerUnaryThinRequestEncodingMachine
private abbrev ThinRowsReverse := steinerUnaryReverseCutRowsMachine
private abbrev ThinRowsSymbol := SteinerThinAdmissionSymbol
private abbrev ThinRowsWord := List ThinRowsSymbol
private abbrev ThinRowsGraphWord := List SteinerGraphSeedStartSymbol
private abbrev ThinRowsPorts := Fin 6

private instance : Fintype ThinRowsEncode.Λ := ThinRowsEncode.ΛFin
private instance : Fintype ThinRowsReverse.Λ := ThinRowsReverse.ΛFin
private instance : Fintype ThinRowsEncode.σ := ThinRowsEncode.σFin
private instance : Fintype ThinRowsReverse.σ := ThinRowsReverse.σFin
private instance : Fintype ThinRowsSymbol := ThinRowsEncode.Γk₀Fin

private inductive ThinRowsLabel where
  | encode (phase : ThinRowsEncode.Λ)
  | reverse (phase : ThinRowsReverse.Λ)
  | finish
  deriving Fintype

private abbrev ThinRowsRegister := ThinRowsEncode.σ × ThinRowsReverse.σ
private abbrev ThinRowsProgram :=
  StackMachineTag.Program ThinRowsPorts ThinRowsSymbol ThinRowsLabel ThinRowsRegister

private def thinRowsEncodeSlots : Fin 4 ↪ ThinRowsPorts := Fin.castAddEmb 2
private def thinRowsReverseSlots : Fin 3 ↪ ThinRowsPorts := ⟨![3,4,5],by decide⟩
private def thinRowsReverseEntry : ThinRowsLabel := .reverse ThinRowsReverse.main

private def thinRowsEncodeTag :
    StackMachineTag ThinRowsSymbol ThinRowsSymbol ThinRowsEncode.Λ ThinRowsLabel ThinRowsEncode.σ ThinRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,ThinRowsReverse.initialState)
  readRegister := Prod.fst
  writeLabel := .encode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRowsReverseTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinRowsSymbol ThinRowsReverse.Λ
      ThinRowsLabel ThinRowsReverse.σ ThinRowsRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun r => (ThinRowsEncode.initialState,r)
  readRegister := Prod.snd
  writeLabel := .reverse
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRowsProgram : ThinRowsLabel → ThinRowsProgram
  | .encode phase => StackIndexEmbedding.statement thinRowsEncodeSlots
      (thinRowsEncodeTag.returningStatement thinRowsReverseEntry (ThinRowsEncode.m phase))
  | .reverse phase => StackIndexEmbedding.statement thinRowsReverseSlots
      (thinRowsReverseTag.returningStatement .finish (ThinRowsReverse.m phase))
  | .finish => halt

/-- Recoding writes directly onto the existing row reverser's input tape. -/
abbrev steinerUnaryThinChronologicalRowsMachine : FinTM2 where
  K := ThinRowsPorts
  k₀ := 0
  k₁ := 5
  Γ _ := ThinRowsSymbol
  Λ := ThinRowsLabel
  σ := ThinRowsRegister
  main := .encode ThinRowsEncode.main
  initialState := (ThinRowsEncode.initialState,ThinRowsReverse.initialState)
  m := thinRowsProgram

private abbrev ThinRowsHost := steinerUnaryThinChronologicalRowsMachine
private abbrev ThinRowsRun (first last : ThinRowsHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinRowsHost.step first (some last) time

private def thinRowsTapes (original encoded : ThinRowsWord) (suffix : ThinRowsGraphWord) :
    ThinRowsPorts → ThinRowsWord := ![original,[],[],encoded,[],suffix.map Sum.inl]

private def thinRowsCfg (phase : Option ThinRowsLabel)
    (original encoded : ThinRowsWord) (suffix : ThinRowsGraphWord) : ThinRowsHost.Cfg :=
  ⟨phase,ThinRowsHost.initialState,thinRowsTapes original encoded suffix⟩

def steinerUnaryThinChronologicalRowsStart (history : ThinRowsWord) (suffix : ThinRowsGraphWord) : ThinRowsHost.Cfg :=
  thinRowsCfg (some ThinRowsHost.main) history [] suffix

def steinerUnaryThinChronologicalRowsHalted (history : ThinRowsWord) (output : ThinRowsGraphWord) : ThinRowsHost.Cfg :=
  thinRowsCfg none history [] output

private theorem thinRowsMountedEncode (original encoded : ThinRowsWord) (suffix : ThinRowsGraphWord) :
    StackIndexEmbedding.tapesAt thinRowsEncodeSlots ![original,[],[],encoded]
      (thinRowsTapes original [] suffix) = thinRowsTapes original encoded suffix := by
  funext port
  fin_cases port
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 0
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 1
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 2
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 3
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)

private theorem thinRowsMountedReverse (original input : ThinRowsWord) (output : ThinRowsGraphWord) :
    StackIndexEmbedding.tapesAt thinRowsReverseSlots ![input,[],output.map Sum.inl]
      (thinRowsTapes original [] []) = thinRowsTapes original input output := by
  funext port
  fin_cases port
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 0
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 1
  · exact StackIndexEmbedding.tapesAt_image _ _ _ 2

private def thinRowsThen {first middle last : ThinRowsHost.Cfg} {m n : ℕ}
    (before : ThinRowsRun first middle m) (after : ThinRowsRun middle last n) : ThinRowsRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Convert the original history and emit the reversed row list in the native
service alphabet, preserving all original rows and the output suffix. -/
noncomputable def steinerUnaryThinChronologicalRowsMachine_run {n : ℕ}
    (newestFirst : List (Fin n × Fin n)) (suffix : ThinRowsGraphWord) :
    let original := (newestFirst.flatMap steinerForestOriginalRoundArrivalWord).map Sum.inr
    let encoded := encodeSteinerUnaryCutRowStream newestFirst
    let output := encodeSteinerUnaryCutRowStream newestFirst.reverse++suffix
    ThinRowsRun (steinerUnaryThinChronologicalRowsStart original suffix)
      (steinerUnaryThinChronologicalRowsHalted original output)
      ((6*n*newestFirst.length+3)+(3*encoded.length+1)+1) := by
  intro original encoded output
  let extra := thinRowsTapes original [] suffix
  let before := steinerUnaryThinRequestEncodingStart original []
  let after := steinerUnaryThinRequestEncodingHalted original (encoded.map Sum.inl)
  have encodedRun := steinerUnaryThinRequestEncodingRows_run newestFirst []
  simp only [List.append_nil] at encodedRun
  have recoded := StackIndexEmbedding.mountedReturn_run thinRowsEncodeSlots thinRowsEncodeTag thinRowsReverseEntry
    extra (base := ThinRowsEncode.m) (host := thinRowsProgram) (fun _ => rfl) encodedRun
  have beforeExact : StackIndexEmbedding.mountedReturn thinRowsEncodeSlots thinRowsEncodeTag thinRowsReverseEntry
      extra before = steinerUnaryThinChronologicalRowsStart original suffix := by
    change (⟨some ThinRowsHost.main,ThinRowsHost.initialState,StackIndexEmbedding.tapesAt
      thinRowsEncodeSlots (fun i => ((![original,[],[],[]] : Fin 4 → ThinRowsWord) i).map id) extra⟩ :
      ThinRowsHost.Cfg)=_
    simp only [List.map_id,extra,thinRowsMountedEncode]
    rfl
  have afterExact : StackIndexEmbedding.mountedReturn thinRowsEncodeSlots thinRowsEncodeTag thinRowsReverseEntry
      extra after = thinRowsCfg (some thinRowsReverseEntry) original (encoded.map Sum.inl) suffix := by
    change (⟨some thinRowsReverseEntry,ThinRowsHost.initialState,StackIndexEmbedding.tapesAt
      thinRowsEncodeSlots (fun i => ((![original,[],[],encoded.map Sum.inl] : Fin 4 → ThinRowsWord) i).map id)
      extra⟩ : ThinRowsHost.Cfg)=_
    simp only [List.map_id,extra,thinRowsMountedEncode]
    rfl
  change ThinRowsRun (StackIndexEmbedding.mountedReturn thinRowsEncodeSlots thinRowsEncodeTag
    thinRowsReverseEntry extra before) (StackIndexEmbedding.mountedReturn thinRowsEncodeSlots thinRowsEncodeTag
    thinRowsReverseEntry extra after) _ at recoded
  rw [beforeExact,afterExact] at recoded
  let archive := thinRowsTapes original [] []
  have flip := steinerUnaryReverseCutRowsMachine_frame newestFirst suffix
  have reversed := StackIndexEmbedding.mountedReturn_run thinRowsReverseSlots thinRowsReverseTag .finish archive
    (base := ThinRowsReverse.m) (host := thinRowsProgram) (fun _ => rfl) flip
  have startReverse : (fun i : Fin 3 => ((![encoded,[],suffix] : Fin 3 → ThinRowsGraphWord) i).map
      (Sum.inl : SteinerGraphSeedStartSymbol → ThinRowsSymbol)) = ![encoded.map Sum.inl,[],suffix.map Sum.inl] := by
    funext i
    fin_cases i <;> rfl
  have stopReverse : (fun i : Fin 3 => ((![[],[],output] : Fin 3 → ThinRowsGraphWord) i).map
      (Sum.inl : SteinerGraphSeedStartSymbol → ThinRowsSymbol)) = ![[],[],output.map Sum.inl] := by
    funext i
    fin_cases i <;> rfl
  change ThinRowsRun
    ⟨some thinRowsReverseEntry,ThinRowsHost.initialState,StackIndexEmbedding.tapesAt thinRowsReverseSlots
      (fun i => ((![encoded,[],suffix] : Fin 3 → ThinRowsGraphWord) i).map Sum.inl) archive⟩
    ⟨some .finish,ThinRowsHost.initialState,StackIndexEmbedding.tapesAt thinRowsReverseSlots
      (fun i => ((![[],[],output] : Fin 3 → ThinRowsGraphWord) i).map Sum.inl) archive⟩ _ at reversed
  rw [startReverse,stopReverse,show archive=thinRowsTapes original [] [] from rfl,
    thinRowsMountedReverse,thinRowsMountedReverse] at reversed
  have finish : ThinRowsRun (thinRowsCfg (some .finish) original [] output)
      (steinerUnaryThinChronologicalRowsHalted original output) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinRowsThen (thinRowsThen recoded reversed) finish

end OnlineReachabilityPreservers
