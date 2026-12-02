import OnlineReachabilityPreservers.SteinerUnaryThinSeedResidues
import OnlineReachabilityPreservers.SteinerUnaryThinSeedWordFrame

/-! Accept the raw seed, measure its blocks, and return the exact rank archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedRanksFrame := steinerUnaryThinSeedWordFrameMachine
private abbrev ThinSeedRanksBatch := steinerUnaryThinSeedResiduesMachine
private abbrev ThinSeedRanksPort := Fin 24
private abbrev ThinSeedRanksSymbol := SteinerSeedWordsSymbol
private abbrev ThinSeedRanksWord := List ThinSeedRanksSymbol

private instance : Fintype ThinSeedRanksFrame.Λ := ThinSeedRanksFrame.ΛFin
private instance : Fintype ThinSeedRanksFrame.σ := ThinSeedRanksFrame.σFin
private instance : Fintype ThinSeedRanksBatch.Λ := ThinSeedRanksBatch.ΛFin
private instance : Fintype ThinSeedRanksBatch.σ := ThinSeedRanksBatch.σFin

private inductive ThinSeedRanksLabel where
  | prepare (state : ThinSeedRanksFrame.Λ)
  | decode (state : ThinSeedRanksBatch.Λ)
  | finish
  deriving Fintype

private abbrev ThinSeedRanksRegister := ThinSeedRanksFrame.σ × ThinSeedRanksBatch.σ
private abbrev ThinSeedRanksCode := StackMachineTag.Program ThinSeedRanksPort ThinSeedRanksSymbol
  ThinSeedRanksLabel ThinSeedRanksRegister

private def thinSeedRanksInitial : ThinSeedRanksRegister := (ThinSeedRanksFrame.initialState,ThinSeedRanksBatch.initialState)
private def thinSeedRanksFrameSlots : Fin 7 ↪ ThinSeedRanksPort := ⟨![14,19,20,21,22,23,16],by decide⟩
private def thinSeedRanksBatchSlots : Fin 19 ↪ ThinSeedRanksPort := Fin.castAddEmb 5
private def thinSeedRanksEntry : ThinSeedRanksLabel := .decode ThinSeedRanksBatch.main
private def thinSeedRanksBit (bit : Bool) : ThinSeedRanksSymbol := Sum.inr (some bit)
private def thinSeedRanksTallies (n : ℕ) : ThinSeedRanksWord := List.replicate n (thinSeedRanksBit true)

private def thinSeedRanksFrameTag : StackMachineTag ThinSeedRanksSymbol ThinSeedRanksSymbol
    ThinSeedRanksFrame.Λ ThinSeedRanksLabel ThinSeedRanksFrame.σ ThinSeedRanksRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinSeedRanksBatch.initialState)
  readRegister := Prod.fst
  writeLabel := .prepare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedRanksBatchTag : StackMachineTag ThinSeedRanksSymbol ThinSeedRanksSymbol
    ThinSeedRanksBatch.Λ ThinSeedRanksLabel ThinSeedRanksBatch.σ ThinSeedRanksRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (ThinSeedRanksFrame.initialState,state)
  readRegister := Prod.snd
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedRanksProgram : ThinSeedRanksLabel → ThinSeedRanksCode
  | .prepare state => StackIndexEmbedding.statement thinSeedRanksFrameSlots
      (thinSeedRanksFrameTag.returningStatement thinSeedRanksEntry (ThinSeedRanksFrame.m state))
  | .decode state => StackIndexEmbedding.statement thinSeedRanksBatchSlots
      (thinSeedRanksBatchTag.returningStatement .finish (ThinSeedRanksBatch.m state))
  | .finish => halt

/-- Read a raw bit stream on the shared tape and decode its prescribed blocks. -/
abbrev steinerUnaryThinSeedRanksMachine : FinTM2 where
  K := ThinSeedRanksPort
  k₀ := 16
  k₁ := 18
  Γ _ := ThinSeedRanksSymbol
  Λ := ThinSeedRanksLabel
  σ := ThinSeedRanksRegister
  main := .prepare ThinSeedRanksFrame.main
  initialState := thinSeedRanksInitial
  m := thinSeedRanksProgram

private abbrev ThinSeedRanksHost := steinerUnaryThinSeedRanksMachine
private abbrev ThinSeedRanksRun (first last : ThinSeedRanksHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedRanksHost.step first (some last) time

private def thinSeedRanksLower (low : Fin 19 → ThinSeedRanksWord) (width : ℕ)
    (port : ThinSeedRanksPort) : ThinSeedRanksWord :=
  Fin.addCases (m := 19) (n := 5) (motive := fun _ => ThinSeedRanksWord)
    low (fun i => if i=4 then thinSeedRanksTallies width else []) port

private def thinSeedRanksTapes (m width : ℕ) (queue archive : ThinSeedRanksWord) :
    ThinSeedRanksPort → ThinSeedRanksWord :=
  thinSeedRanksLower (steinerUnaryThinSeedResiduesStart m queue archive).stk width

private def thinSeedRanksCfg (phase : Option ThinSeedRanksLabel) (m width : ℕ)
    (queue archive : ThinSeedRanksWord) : ThinSeedRanksHost.Cfg :=
  ⟨phase,thinSeedRanksInitial,thinSeedRanksTapes m width queue archive⟩

def steinerUnaryThinSeedRanksStart (m : ℕ) (bits : List Bool) (archive : ThinSeedRanksWord) : ThinSeedRanksHost.Cfg :=
  thinSeedRanksCfg (some ThinSeedRanksHost.main) m 0 (bits.map thinSeedRanksBit) archive

def steinerUnaryThinSeedRanksHalted (m width : ℕ) (queue archive : ThinSeedRanksWord) : ThinSeedRanksHost.Cfg :=
  thinSeedRanksCfg none m width queue archive

private theorem thinSeedRanksTapes_chart (m width : ℕ) (queue archive : ThinSeedRanksWord) :
    thinSeedRanksTapes m width queue archive = fun port =>
      if port=14 then thinSeedRanksTallies m else if port=16 then queue else if port=18 then archive
      else if port=23 then thinSeedRanksTallies width else [] := by
  unfold thinSeedRanksTapes
  rw [steinerUnaryThinSeedResiduesStart_tapes]
  funext port
  fin_cases port <;> rfl

/-- Only the count, unread suffix, reversed ranks and computed width are live at return. -/
theorem steinerUnaryThinSeedRanksHalted_tapes (m width : ℕ) (queue archive : ThinSeedRanksWord) :
    (steinerUnaryThinSeedRanksHalted m width queue archive).stk = fun port =>
      if port=14 then thinSeedRanksTallies m else if port=16 then queue else if port=18 then archive
      else if port=23 then thinSeedRanksTallies width else [] :=
  thinSeedRanksTapes_chart m width queue archive

private def thinSeedRanksFrameTapes (m width : ℕ) (queue : ThinSeedRanksWord) : Fin 7 → ThinSeedRanksWord :=
  ![thinSeedRanksTallies m,[],[],[],[],thinSeedRanksTallies width,queue]

private theorem thinSeedRanksFrameStart_tapes (m : ℕ) (bits : List Bool) :
    (steinerUnaryThinSeedWordFrameStart m bits).stk = thinSeedRanksFrameTapes m 0 (bits.map thinSeedRanksBit) := by
  funext slot
  fin_cases slot <;> rfl

private theorem thinSeedRanksFrameHalted_tapes (m width : ℕ) (queue : ThinSeedRanksWord) :
    (steinerUnaryThinSeedWordFrameHalted m width queue).stk = thinSeedRanksFrameTapes m width queue := by
  funext slot
  fin_cases slot <;> rfl

private theorem thinSeedRanksFramePlaced (m width : ℕ) (queue archive : ThinSeedRanksWord) :
    StackIndexEmbedding.tapesAt thinSeedRanksFrameSlots (thinSeedRanksFrameTapes m width queue)
      (thinSeedRanksTapes 0 0 [] archive) = thinSeedRanksTapes m width queue archive := by
  funext port
  by_cases live : ∃ i, thinSeedRanksFrameSlots i=port
  · obtain ⟨i,rfl⟩ := live
    rw [StackIndexEmbedding.tapesAt_image,thinSeedRanksTapes_chart]
    fin_cases i <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => live ⟨i,equal⟩)]
    have notCount : port≠14 := fun same => live ⟨0,same.symm⟩
    have notWidth : port≠23 := fun same => live ⟨5,same.symm⟩
    have notQueue : port≠16 := fun same => live ⟨6,same.symm⟩
    simp only [thinSeedRanksTapes_chart,notCount,notWidth,notQueue,ite_false]

private theorem thinSeedRanksBatchPlaced (low : Fin 19 → ThinSeedRanksWord) (width : ℕ) :
    StackIndexEmbedding.tapesAt thinSeedRanksBatchSlots low (thinSeedRanksLower (fun _ => []) width) =
      thinSeedRanksLower low width := by
  funext port
  refine Fin.addCases (m := 19) (n := 5) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinSeedRanksBatchSlots low _ (thinSeedRanksBatchSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinSeedRanksLower,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinSeedRanksLower,Fin.addCases_right]
    · intro child equal
      have values := congrArg (fun j : Fin 24 => j.val) equal
      change child.val=19+i.val at values
      omega

private def thinSeedRanksThen {first middle last : ThinSeedRanksHost.Cfg} {x y : ℕ}
    (before : ThinSeedRanksRun first middle x) (after : ThinSeedRanksRun middle last y) : ThinSeedRanksRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinSeedRanksFrameRun (m width : ℕ) (bits : List Bool)
    (framed archive : ThinSeedRanksWord) (clock : ℕ)
    (run : EvalsToInTime ThinSeedRanksFrame.step (steinerUnaryThinSeedWordFrameStart m bits)
      (some (steinerUnaryThinSeedWordFrameHalted m width framed)) clock) :
    ThinSeedRanksRun (steinerUnaryThinSeedRanksStart m bits archive)
      (thinSeedRanksCfg (some thinSeedRanksEntry) m width framed archive) clock := by
  let before := steinerUnaryThinSeedWordFrameStart m bits
  let after := steinerUnaryThinSeedWordFrameHalted m width framed
  let extra := thinSeedRanksTapes 0 0 [] archive
  have lift := StackIndexEmbedding.mountedReturn_run thinSeedRanksFrameSlots thinSeedRanksFrameTag
    thinSeedRanksEntry extra (base := ThinSeedRanksFrame.m) (host := thinSeedRanksProgram) (fun _ => rfl) run
  change ThinSeedRanksRun
    ⟨some ThinSeedRanksHost.main,thinSeedRanksInitial,StackIndexEmbedding.tapesAt thinSeedRanksFrameSlots
      (fun i => (before.stk i).map id) extra⟩
    ⟨some thinSeedRanksEntry,thinSeedRanksInitial,StackIndexEmbedding.tapesAt thinSeedRanksFrameSlots
      (fun i => (after.stk i).map id) extra⟩ clock at lift
  simp only [List.map_id,before,after,extra,thinSeedRanksFrameStart_tapes,thinSeedRanksFrameHalted_tapes,
    thinSeedRanksFramePlaced] at lift
  exact lift

private noncomputable def thinSeedRanksBatchRun (m width : ℕ) (framed unread old new : ThinSeedRanksWord)
    (clock : ℕ) (run : EvalsToInTime ThinSeedRanksBatch.step (steinerUnaryThinSeedResiduesStart m framed old)
      (some (steinerUnaryThinSeedResiduesHalted m unread new)) clock) :
    ThinSeedRanksRun (thinSeedRanksCfg (some thinSeedRanksEntry) m width framed old)
      (steinerUnaryThinSeedRanksHalted m width unread new) (clock+1) := by
  let before := steinerUnaryThinSeedResiduesStart m framed old
  let after := steinerUnaryThinSeedResiduesHalted m unread new
  let extra := thinSeedRanksLower (fun _ => []) width
  have lift := StackIndexEmbedding.mountedReturn_run thinSeedRanksBatchSlots thinSeedRanksBatchTag
    .finish extra (base := ThinSeedRanksBatch.m) (host := thinSeedRanksProgram) (fun _ => rfl) run
  change ThinSeedRanksRun
    ⟨some thinSeedRanksEntry,thinSeedRanksInitial,StackIndexEmbedding.tapesAt thinSeedRanksBatchSlots
      (fun i => (before.stk i).map id) extra⟩
    ⟨some .finish,thinSeedRanksInitial,StackIndexEmbedding.tapesAt thinSeedRanksBatchSlots
      (fun i => (after.stk i).map id) extra⟩ clock at lift
  simp only [List.map_id,extra,thinSeedRanksBatchPlaced,before,after,steinerUnaryThinSeedResiduesHalted_tapes] at lift
  have finish : ThinSeedRanksRun (thinSeedRanksCfg (some .finish) m width unread new)
      (steinerUnaryThinSeedRanksHalted m width unread new) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinSeedRanksThen lift finish

/-- From the raw bit prefix, compute every fair rank with a cubic transition allowance in the arc count. -/
noncomputable def steinerUnaryThinSeedRanksMachine_rows (m : ℕ) (rows : List (Fin (thinModuloWidth m) → Bool))
    (tail : List Bool) (archive : ThinSeedRanksWord) (count : rows.length=m) :
    let ranks := rows.map (fun bits => (uniformBitsEquiv (thinModuloWidth m) bits).val%m)
    ThinSeedRanksRun (steinerUnaryThinSeedRanksStart m (rows.flatMap List.ofFn++tail) archive)
      (steinerUnaryThinSeedRanksHalted m (thinModuloWidth m) (Sum.inl false::tail.map thinSeedRanksBit)
        ((encodeSteinerThinSeedRanks ranks).reverse++archive))
      (84*m^3+39*m^2+71*m+27) := by
  intro ranks
  let framed := encodeSteinerSeedWordRows (thinModuloWidth m)
    (rows.map (uniformBitsEquiv (thinModuloWidth m))) tail
  have first := thinSeedRanksFrameRun m (thinModuloWidth m) (rows.flatMap List.ofFn++tail) framed archive _
    (steinerUnaryThinSeedWordFrameMachine_rows m rows tail count)
  have second := thinSeedRanksBatchRun m (thinModuloWidth m) framed (Sum.inl false::tail.map thinSeedRanksBit)
    archive ((encodeSteinerThinSeedRanks ranks).reverse++archive) _
    (steinerUnaryThinSeedResiduesMachine_fair m rows tail archive count)
  have run := thinSeedRanksThen first second
  rw [show (6*m^2+29*m+25)+((84*m^3+33*m^2+42*m+1)+1) = 84*m^3+39*m^2+71*m+27 by omega] at run
  exact run

/-- Insufficient bits yield an empty queue and preserve the existing rank archive. -/
noncomputable def steinerUnaryThinSeedRanksMachine_short (m : ℕ) (bits : List Bool) (archive : ThinSeedRanksWord)
    (short : bits.length<m*thinModuloWidth m) :
    ThinSeedRanksRun (steinerUnaryThinSeedRanksStart m bits archive)
      (steinerUnaryThinSeedRanksHalted m (thinModuloWidth m) [] archive) (6*m^2+29*m+27) := by
  have absent := (consumeSteinerSeedWords_eq_none_iff (thinModuloWidth m) m bits).mpr short
  have read := steinerUnaryThinSeedWordFrameMachine_run m bits
  simp only [steinerFixedSeedWordsAnswer,absent,Option.map_none,Option.getD_none] at read
  have first := thinSeedRanksFrameRun m (thinModuloWidth m) bits [] archive _ read
  have second := thinSeedRanksBatchRun m (thinModuloWidth m) [] [] archive archive _
    (steinerUnaryThinSeedResiduesMachine_empty m archive)
  have run := thinSeedRanksThen first second
  rw [show (6*m^2+29*m+25)+(1+1) = 6*m^2+29*m+27 by omega] at run
  exact run

end OnlineReachabilityPreservers
