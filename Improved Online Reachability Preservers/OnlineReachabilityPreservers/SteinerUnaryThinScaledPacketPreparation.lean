import OnlineReachabilityPreservers.SteinerUnaryThinRoundingFactorPair
import OnlineReachabilityPreservers.SteinerUnaryThinScaledSamplePackets

/-! Use the original cutoff and dimension to rescale the native sample archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPacketPrepareFactors := steinerUnaryThinRoundingFactorPairMachine
private abbrev ThinPacketPrepareScale := steinerUnaryThinScaledSamplePacketsMachine
private abbrev ThinPacketPreparePort := Fin 26
private abbrev ThinPacketPrepareSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinPacketPrepareWord := List ThinPacketPrepareSymbol

private instance : Fintype ThinPacketPrepareFactors.Λ := ThinPacketPrepareFactors.ΛFin
private instance : Fintype ThinPacketPrepareFactors.σ := ThinPacketPrepareFactors.σFin
private instance : Fintype ThinPacketPrepareScale.Λ := ThinPacketPrepareScale.ΛFin
private instance : Fintype ThinPacketPrepareScale.σ := ThinPacketPrepareScale.σFin

private inductive ThinPacketPrepareLabel where
  | factors (state : ThinPacketPrepareFactors.Λ)
  | scale (state : ThinPacketPrepareScale.Λ)
  | finish
  deriving Fintype

private abbrev ThinPacketPrepareRegister := ThinPacketPrepareFactors.σ × ThinPacketPrepareScale.σ
private abbrev ThinPacketPrepareCode := StackMachineTag.Program ThinPacketPreparePort ThinPacketPrepareSymbol
  ThinPacketPrepareLabel ThinPacketPrepareRegister

private def thinPacketPrepareInitial : ThinPacketPrepareRegister :=
  (ThinPacketPrepareFactors.initialState,ThinPacketPrepareScale.initialState)
private def thinPacketPrepareFactorSlots : Fin 14 ↪ ThinPacketPreparePort :=
  ⟨![14,15,16,17,18,19,20,21,22,23,24,25,7,8],by decide⟩
private def thinPacketPrepareScaleSlots : Fin 14 ↪ ThinPacketPreparePort := Fin.castAddEmb 12
private def thinPacketPrepareFactorEntry : ThinPacketPrepareLabel := .factors ThinPacketPrepareFactors.main
private def thinPacketPrepareScaleEntry : ThinPacketPrepareLabel := .scale ThinPacketPrepareScale.main

private def thinPacketPrepareFactorTag :
    StackMachineTag ThinPacketPrepareSymbol ThinPacketPrepareSymbol ThinPacketPrepareFactors.Λ
      ThinPacketPrepareLabel ThinPacketPrepareFactors.σ ThinPacketPrepareRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinPacketPrepareScale.initialState)
  readRegister := Prod.fst
  writeLabel := .factors
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPacketPrepareScaleTag :
    StackMachineTag ThinPacketPrepareSymbol ThinPacketPrepareSymbol ThinPacketPrepareScale.Λ
      ThinPacketPrepareLabel ThinPacketPrepareScale.σ ThinPacketPrepareRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (ThinPacketPrepareFactors.initialState,state)
  readRegister := Prod.snd
  writeLabel := .scale
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPacketPrepareProgram : ThinPacketPrepareLabel → ThinPacketPrepareCode
  | .factors state => StackIndexEmbedding.statement thinPacketPrepareFactorSlots
    (thinPacketPrepareFactorTag.returningStatement thinPacketPrepareScaleEntry (ThinPacketPrepareFactors.m state))
  | .scale state => StackIndexEmbedding.statement thinPacketPrepareScaleSlots
    (thinPacketPrepareScaleTag.returningStatement .finish (ThinPacketPrepareScale.m state))
  | .finish => halt

/-- Compute both factors before passing their unary words to the sample archive loop. -/
abbrev steinerUnaryThinScaledPacketPreparationMachine : FinTM2 where
  K := ThinPacketPreparePort
  k₀ := 14
  k₁ := 11
  Γ _ := ThinPacketPrepareSymbol
  Λ := ThinPacketPrepareLabel
  σ := ThinPacketPrepareRegister
  main := thinPacketPrepareFactorEntry
  initialState := thinPacketPrepareInitial
  m := thinPacketPrepareProgram

private abbrev ThinPacketPrepareHost := steinerUnaryThinScaledPacketPreparationMachine
private abbrev ThinPacketPrepareRun (first last : ThinPacketPrepareHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinPacketPrepareHost.step first (some last) time

private def thinPacketPrepareBits (bits : List Bool) : ThinPacketPrepareWord :=
  bits.map (steinerGraphSeedWordSymbol ∘ some)
private def thinPacketPrepareTallies (n : ℕ) : ThinPacketPrepareWord :=
  List.replicate n (steinerGraphSeedWordSymbol (some true))

private def thinPacketPrepareTapes (cutoff : List Bool) (n A B : ℕ) (dimension : List Bool)
    (stored archive : ThinPacketPrepareWord) (port : ThinPacketPreparePort) : ThinPacketPrepareWord :=
  if port=7 then thinPacketPrepareTallies A else if port=8 then thinPacketPrepareTallies B
  else if port=11 then archive else if port=13 then stored
  else if port=14 then thinPacketPrepareBits cutoff else if port=15 then thinPacketPrepareTallies n
  else if port=25 then thinPacketPrepareBits dimension else []

private def thinPacketPrepareCfg (phase : Option ThinPacketPrepareLabel) (cutoff : List Bool) (n A B : ℕ)
    (dimension : List Bool) (stored archive : ThinPacketPrepareWord) : ThinPacketPrepareHost.Cfg :=
  ⟨phase,thinPacketPrepareInitial,thinPacketPrepareTapes cutoff n A B dimension stored archive⟩

def steinerUnaryThinScaledPacketPreparationStart (cutoff : List Bool) (n : ℕ)
    (stored archive : ThinPacketPrepareWord) : ThinPacketPrepareHost.Cfg :=
  thinPacketPrepareCfg (some thinPacketPrepareFactorEntry) cutoff n 0 0 [] stored archive

def steinerUnaryThinScaledPacketPreparationHalted (cutoff : List Bool) (n A B : ℕ)
    (archive : ThinPacketPrepareWord) : ThinPacketPrepareHost.Cfg :=
  thinPacketPrepareCfg none cutoff n A B n.bits [] archive

theorem steinerUnaryThinScaledPacketPreparationStart_tapes (cutoff : List Bool) (n : ℕ)
    (stored archive : ThinPacketPrepareWord) :
    (steinerUnaryThinScaledPacketPreparationStart cutoff n stored archive).stk = fun i =>
      if i=11 then archive else if i=13 then stored else if i=14 then cutoff.map (steinerGraphSeedWordSymbol ∘ some)
      else if i=15 then List.replicate n (steinerGraphSeedWordSymbol (some true)) else [] := by
  funext port
  fin_cases port <;> rfl

theorem steinerUnaryThinScaledPacketPreparationHalted_tapes (cutoff : List Bool) (n A B : ℕ)
    (archive : ThinPacketPrepareWord) :
    (steinerUnaryThinScaledPacketPreparationHalted cutoff n A B archive).stk = fun i =>
      if i=7 then List.replicate A (steinerGraphSeedWordSymbol (some true))
      else if i=8 then List.replicate B (steinerGraphSeedWordSymbol (some true))
      else if i=11 then archive else if i=14 then cutoff.map (steinerGraphSeedWordSymbol ∘ some)
      else if i=15 then List.replicate n (steinerGraphSeedWordSymbol (some true))
      else if i=25 then n.bits.map (steinerGraphSeedWordSymbol ∘ some) else [] := by
  funext port
  fin_cases port <;> rfl

private def thinPacketPrepareFactorTapes (cutoff : List Bool) (n A B : ℕ) (dimension : List Bool)
    (port : Fin 14) : ThinPacketPrepareWord :=
  if port=0 then thinPacketPrepareBits cutoff else if port=1 then thinPacketPrepareTallies n
  else if port=11 then thinPacketPrepareBits dimension else if port=12 then thinPacketPrepareTallies A
  else if port=13 then thinPacketPrepareTallies B else []

private def thinPacketPrepareFactorCarry (stored archive : ThinPacketPrepareWord)
    (port : ThinPacketPreparePort) : ThinPacketPrepareWord :=
  if port=11 then archive else if port=13 then stored else []

private theorem thinPacketPrepareFactorMounted (cutoff : List Bool) (n A B : ℕ) (dimension : List Bool)
    (stored archive : ThinPacketPrepareWord) :
    StackIndexEmbedding.tapesAt thinPacketPrepareFactorSlots
      (thinPacketPrepareFactorTapes cutoff n A B dimension) (thinPacketPrepareFactorCarry stored archive) =
    thinPacketPrepareTapes cutoff n A B dimension stored archive := by
  funext port
  by_cases present : ∃ i, thinPacketPrepareFactorSlots i=port
  · obtain ⟨i,rfl⟩ := present
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 14) : thinPacketPrepareFactorSlots i≠port := fun h => present ⟨i,h⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have noA : port≠7 := fun h => outside 12 h.symm
    have noB : port≠8 := fun h => outside 13 h.symm
    have noCutoff : port≠14 := fun h => outside 0 h.symm
    have noCount : port≠15 := fun h => outside 1 h.symm
    have noDimension : port≠25 := fun h => outside 11 h.symm
    simp only [thinPacketPrepareFactorCarry,thinPacketPrepareTapes,noA,noB,noCutoff,noCount,noDimension,ite_false]

private def thinPacketPrepareScaleCarry (cutoff : List Bool) (n : ℕ) (port : ThinPacketPreparePort) : ThinPacketPrepareWord :=
  if port=14 then thinPacketPrepareBits cutoff else if port=15 then thinPacketPrepareTallies n
  else if port=25 then thinPacketPrepareBits n.bits else []

private theorem thinPacketPrepareScaleMounted (cutoff : List Bool) (n A B : ℕ) (stored archive : ThinPacketPrepareWord) :
    StackIndexEmbedding.tapesAt thinPacketPrepareScaleSlots (steinerUnaryThinScaledSamplePacketsStart A B stored archive).stk
      (thinPacketPrepareScaleCarry cutoff n) =thinPacketPrepareTapes cutoff n A B n.bits stored archive := by
  funext port
  refine Fin.addCases (m := 14) (n := 12) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinPacketPrepareScaleSlots _ _ (thinPacketPrepareScaleSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image,steinerUnaryThinScaledSamplePacketsStart_tapes]
    fin_cases i <;> rfl
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · fin_cases i <;> rfl
    · intro k same
      have value := congrArg (fun j : Fin 26 => j.val) same
      change k.val=14+i.val at value
      omega

private def thinPacketPrepareThen {first middle last : ThinPacketPrepareHost.Cfg} {x y : ℕ}
    (before : ThinPacketPrepareRun first middle x) (after : ThinPacketPrepareRun middle last y) :
    ThinPacketPrepareRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinPacketPrepareFactors (cutoff : List Bool) (n : ℕ) (stored archive : ThinPacketPrepareWord) :
    let A := thinRoundingFactor n (min n (binaryWordValue cutoff))
    let B := thinRoundingFactor n n
    ThinPacketPrepareRun (steinerUnaryThinScaledPacketPreparationStart cutoff n stored archive)
      (thinPacketPrepareCfg (some thinPacketPrepareScaleEntry) cutoff n A B n.bits stored archive)
      ((2*n+7)*cutoff.length+2*n^2+139*n+129) := by
  intro A B
  let first := steinerUnaryThinRoundingFactorPairStart cutoff n
  let last := steinerUnaryThinRoundingFactorPairHalted cutoff n A B
  have startTapes : first.stk=thinPacketPrepareFactorTapes cutoff n 0 0 [] := by
    funext i
    fin_cases i <;> rfl
  have finishTapes : last.stk=thinPacketPrepareFactorTapes cutoff n A B n.bits := by
    funext i
    fin_cases i <;> rfl
  have run := StackIndexEmbedding.mountedReturn_run thinPacketPrepareFactorSlots thinPacketPrepareFactorTag
    thinPacketPrepareScaleEntry (thinPacketPrepareFactorCarry stored archive) (base := ThinPacketPrepareFactors.m)
    (host := thinPacketPrepareProgram) (fun _ => rfl) (steinerUnaryThinRoundingFactorPairMachine_run cutoff n)
  change ThinPacketPrepareRun
    ⟨some thinPacketPrepareFactorEntry,thinPacketPrepareInitial,StackIndexEmbedding.tapesAt thinPacketPrepareFactorSlots
      (fun i => (first.stk i).map id) (thinPacketPrepareFactorCarry stored archive)⟩
    ⟨some thinPacketPrepareScaleEntry,thinPacketPrepareInitial,StackIndexEmbedding.tapesAt thinPacketPrepareFactorSlots
      (fun i => (last.stk i).map id) (thinPacketPrepareFactorCarry stored archive)⟩ _ at run
  simp only [List.map_id,startTapes,finishTapes,thinPacketPrepareFactorMounted] at run
  exact run

private noncomputable def thinPacketPrepareScale (cutoff : List Bool) (n A B : ℕ)
    (stored old result : ThinPacketPrepareWord) (clock : ℕ)
    (child : EvalsToInTime ThinPacketPrepareScale.step (steinerUnaryThinScaledSamplePacketsStart A B stored old)
      (some (steinerUnaryThinScaledSamplePacketsHalted A B result)) clock) :
    ThinPacketPrepareRun (thinPacketPrepareCfg (some thinPacketPrepareScaleEntry) cutoff n A B n.bits stored old)
      (steinerUnaryThinScaledPacketPreparationHalted cutoff n A B result) (clock+1) := by
  let first := steinerUnaryThinScaledSamplePacketsStart A B stored old
  let last := steinerUnaryThinScaledSamplePacketsHalted A B result
  let extra := thinPacketPrepareScaleCarry cutoff n
  have run := StackIndexEmbedding.mountedReturn_run thinPacketPrepareScaleSlots thinPacketPrepareScaleTag .finish extra
    (base := ThinPacketPrepareScale.m) (host := thinPacketPrepareProgram) (fun _ => rfl) child
  change ThinPacketPrepareRun
    ⟨some thinPacketPrepareScaleEntry,thinPacketPrepareInitial,StackIndexEmbedding.tapesAt thinPacketPrepareScaleSlots
      (fun i => (first.stk i).map id) extra⟩
    ⟨some .finish,thinPacketPrepareInitial,StackIndexEmbedding.tapesAt thinPacketPrepareScaleSlots
      (fun i => (last.stk i).map id) extra⟩ _ at run
  simp only [List.map_id,extra,first,last,steinerUnaryThinScaledSamplePacketsHalted_tapes,thinPacketPrepareScaleMounted] at run
  have done : ThinPacketPrepareRun (thinPacketPrepareCfg (some .finish) cutoff n A B n.bits [] result)
      (steinerUnaryThinScaledPacketPreparationHalted cutoff n A B result) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinPacketPrepareThen run done

/-- Starting with the original cutoff, compute the admission dimension and rescale all ranks natively. -/
noncomputable def steinerUnaryThinScaledPacketPreparationMachine_run {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (cutoff : List Bool) (width rankBound factorBound : ℕ) (archive : ThinPacketPrepareWord)
    (digitFits : ∀ row ∈ rows, row.sample.length≤width) (rankFits : ∀ row ∈ rows, binaryWordValue row.sample≤rankBound)
    (factorFits : thinRoundingFactor n n≤factorBound) :
    let A := thinRoundingFactor n (min n (binaryWordValue cutoff))
    let B := thinRoundingFactor n n
    let stream := encodeSteinerUnaryThinRoundingSampleStream rows
    ThinPacketPrepareRun (steinerUnaryThinScaledPacketPreparationStart cutoff n stream.reverse archive)
      (steinerUnaryThinScaledPacketPreparationHalted cutoff n A B
        ((encodeSteinerUnaryThinRoundingSampleStream (steinerThinRescaleThresholdRows A B rows)).reverse++archive))
      ((2*n+7)*cutoff.length+2*n^2+139*n+132+stream.length+
        rows.length*(2*n+6*width+13*(factorBound*rankBound)+8*rankBound+12*factorBound+36)) := by
  intro A B stream
  have below : A≤B := by
    change min n (binaryWordValue cutoff)+4*(n.log2+1)≤n+4*(n.log2+1)
    exact Nat.add_le_add_right (Nat.min_le_left _ _) _
  have factors := thinPacketPrepareFactors cutoff n stream.reverse archive
  have child := steinerUnaryThinScaledSamplePacketsMachine_run rows A B width rankBound factorBound archive
    digitFits rankFits (below.trans factorFits) factorFits
  have scaled := thinPacketPrepareScale cutoff n A B stream.reverse archive _ _ child
  have run := thinPacketPrepareThen factors scaled
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [stream]
  omega

end OnlineReachabilityPreservers
