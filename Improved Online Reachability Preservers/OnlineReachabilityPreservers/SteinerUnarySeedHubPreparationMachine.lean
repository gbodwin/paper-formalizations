import OnlineReachabilityPreservers.SteinerUnarySeedHubOrderMachine
import OnlineReachabilityPreservers.SteinerUnarySeedHubRanksMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Prepare the ordered hub candidates from a unary dimension and the native hub field. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedHubPrepSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedHubPrepWord := List SeedHubPrepSymbol
private abbrev SeedHubPrepAll := steinerUnaryAllVertexCandidatesMachine
private abbrev SeedHubPrepDraw := steinerUnarySeedHubCandidatesMachine
private abbrev SeedHubPrepOrder := steinerUnarySeedHubOrderMachine
private def seedHubPrepDimensionEnd : SeedHubPrepSymbol := steinerGraphSeedEarlyDivider
private def seedHubPrepBoundary : SeedHubPrepSymbol := .inl ()
private def seedHubPrepTableEnd : SeedHubPrepSymbol := steinerGraphSeedWordSymbol (some false)

/-- Frame the dimension before the decoder's native unary hub field. -/
def encodeSteinerUnarySeedHubPreparation {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubPrepWord) : SeedHubPrepWord :=
  encodeSteinerUnaryAllVertexCandidates n ++ seedHubPrepDimensionEnd :: encodeSteinerUnarySeedHubRanks draws suffix

private instance : DecidableEq SeedHubPrepSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SeedHubPrepSymbol := SeedHubPrepDraw.Γk₀Fin
private instance : Fintype SeedHubPrepAll.Λ := SeedHubPrepAll.ΛFin
private instance : Fintype SeedHubPrepAll.σ := SeedHubPrepAll.σFin
private instance : Fintype SeedHubPrepDraw.Λ := SeedHubPrepDraw.ΛFin
private instance : Fintype SeedHubPrepDraw.σ := SeedHubPrepDraw.σFin
private instance : Fintype SeedHubPrepOrder.Λ := SeedHubPrepOrder.ΛFin
private instance : Fintype SeedHubPrepOrder.σ := SeedHubPrepOrder.σFin

private inductive SeedHubPrepLabel where
  | dimension
  | enumerate (state : SeedHubPrepAll.Λ)
  | draws (state : SeedHubPrepDraw.Λ)
  | copyProbes
  | restoreProbes
  | probeBoundary
  | duplicateProbes
  | reverseDraws
  | prependDraws
  | order (state : SeedHubPrepOrder.Λ)
  | finish
  deriving Fintype

private abbrev SeedHubPrepRegister := Option SeedHubPrepSymbol × SeedHubPrepAll.σ × SeedHubPrepDraw.σ × SeedHubPrepOrder.σ
private abbrev SeedHubPrepCode := StackMachineTag.Program (Fin 12) SeedHubPrepSymbol SeedHubPrepLabel SeedHubPrepRegister
private def seedHubPrepInitial : SeedHubPrepRegister :=
  (none,SeedHubPrepAll.initialState,SeedHubPrepDraw.initialState,SeedHubPrepOrder.initialState)

private def seedHubPrepAllSlots : Fin 3 ↪ Fin 12 where
  toFun port := if port=0 then 0 else if port=1 then 8 else 1
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def seedHubPrepDrawSlots : Fin 4 ↪ Fin 12 where
  toFun port := if port=0 then 10 else Fin.castLE (by decide : 4 ≤ 12) port
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def seedHubPrepOrderSlots : Fin 10 ↪ Fin 12 := Fin.castLEEmb (by decide)

private def seedHubPrepAllTag : StackMachineTag SeedHubPrepSymbol SeedHubPrepSymbol
    SeedHubPrepAll.Λ SeedHubPrepLabel SeedHubPrepAll.σ SeedHubPrepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .enumerate
  writeRegister state := (none,state,SeedHubPrepDraw.initialState,SeedHubPrepOrder.initialState)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubPrepDrawTag : StackMachineTag SeedHubPrepSymbol SeedHubPrepSymbol
    SeedHubPrepDraw.Λ SeedHubPrepLabel SeedHubPrepDraw.σ SeedHubPrepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .draws
  writeRegister state := (none,SeedHubPrepAll.initialState,state,SeedHubPrepOrder.initialState)
  readRegister register := register.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubPrepOrderTag : StackMachineTag SeedHubPrepSymbol SeedHubPrepSymbol
    SeedHubPrepOrder.Λ SeedHubPrepLabel SeedHubPrepOrder.σ SeedHubPrepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .order
  writeRegister state := (none,SeedHubPrepAll.initialState,SeedHubPrepDraw.initialState,state)
  readRegister register := register.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubPrepRecord (symbol : Option SeedHubPrepSymbol) : SeedHubPrepRegister := (symbol,seedHubPrepInitial.2)

private def seedHubPrepMove (source destination : Fin 12) (apart : source ≠ destination) (delimiter : Option SeedHubPrepSymbol)
    (insert : SeedHubPrepWord) (again after : SeedHubPrepLabel) : StackPrefixMove (Fin 12) SeedHubPrepSymbol SeedHubPrepLabel SeedHubPrepRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := seedHubPrepInitial
  record := seedHubPrepRecord
  read := Prod.fst
  read_record _ := rfl

private def seedHubPrepDimension := seedHubPrepMove 10 0 (by decide) (some seedHubPrepDimensionEnd) []
  .dimension (.enumerate SeedHubPrepAll.main)
private def seedHubPrepDuplicate := seedHubPrepMove 11 8 (by decide) none [seedHubPrepTableEnd]
  .duplicateProbes .reverseDraws
private def seedHubPrepReverseDraws := seedHubPrepMove 2 3 (by decide) none [] .reverseDraws .prependDraws
private def seedHubPrepPrepend := seedHubPrepMove 3 8 (by decide) none [] .prependDraws (.order SeedHubPrepOrder.main)

private def seedHubPrepCopy : StackWordCopy (Fin 12) SeedHubPrepSymbol SeedHubPrepLabel SeedHubPrepRegister where
  source := 8
  scratch := 3
  destination := 11
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyProbes
  restore := .restoreProbes
  after := some .probeBoundary
  initial := seedHubPrepInitial
  record := seedHubPrepRecord
  read := Prod.fst
  read_record _ := rfl

private def seedHubPrepProgram : SeedHubPrepLabel → SeedHubPrepCode
  | .dimension => seedHubPrepDimension.code
  | .enumerate state => StackIndexEmbedding.statement seedHubPrepAllSlots
      (seedHubPrepAllTag.returningStatement (.draws SeedHubPrepDraw.main) (SeedHubPrepAll.m state))
  | .draws state => StackIndexEmbedding.statement seedHubPrepDrawSlots
      (seedHubPrepDrawTag.returningStatement .copyProbes (SeedHubPrepDraw.m state))
  | .copyProbes => seedHubPrepCopy.scanCode
  | .restoreProbes => seedHubPrepCopy.restorePart.code
  | .probeBoundary => push 8 (fun _ => seedHubPrepBoundary) (goto fun _ => .duplicateProbes)
  | .duplicateProbes => seedHubPrepDuplicate.code
  | .reverseDraws => seedHubPrepReverseDraws.code
  | .prependDraws => seedHubPrepPrepend.code
  | .order state => StackIndexEmbedding.statement seedHubPrepOrderSlots
      (seedHubPrepOrderTag.returningStatement .finish (SeedHubPrepOrder.m state))
  | .finish => halt

/-- Read the native seed input, assemble both diagonal words and return the sorted sampled vertices. -/
abbrev steinerUnarySeedHubPreparationMachine : FinTM2 where
  K := Fin 12
  k₀ := 10
  k₁ := 8
  Γ _ := SeedHubPrepSymbol
  Λ := SeedHubPrepLabel
  main := .dimension
  σ := SeedHubPrepRegister
  initialState := seedHubPrepInitial
  m := seedHubPrepProgram

private abbrev SeedHubPrepHost := steinerUnarySeedHubPreparationMachine
private abbrev SeedHubPrepTapes := Fin 12 → SeedHubPrepWord
private def seedHubPrepTapes (unread probes count draws work duplicate : SeedHubPrepWord) : SeedHubPrepTapes :=
  fun port => if port=10 then unread else if port=8 then probes else if port=0 then count
    else if port=2 then draws else if port=3 then work else if port=11 then duplicate else []

private def seedHubPrepCfg (label : Option SeedHubPrepLabel) (tapes : SeedHubPrepTapes) : SeedHubPrepHost.Cfg :=
  ⟨label,seedHubPrepInitial,tapes⟩
private abbrev SeedHubPrepRun (first last : SeedHubPrepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SeedHubPrepHost.step first (some last) ticks

private def seedHubPrepOne {first last : SeedHubPrepHost.Cfg} (step : SeedHubPrepHost.step first = some last) :
    SeedHubPrepRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def seedHubPrepThen {first middle last : SeedHubPrepHost.Cfg} {x y : ℕ}
    (before : SeedHubPrepRun first middle x) (after : SeedHubPrepRun middle last y) :
    SeedHubPrepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem seedHubPrepSetUnread (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 10 word =
      seedHubPrepTapes word probes count draws work duplicate := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubPrepSetProbes (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 8 word =
      seedHubPrepTapes unread word count draws work duplicate := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubPrepSetCount (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 0 word =
      seedHubPrepTapes unread probes word draws work duplicate := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubPrepSetDraws (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 2 word =
      seedHubPrepTapes unread probes count word work duplicate := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubPrepSetWork (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 3 word =
      seedHubPrepTapes unread probes count draws word duplicate := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubPrepSetDuplicate (unread probes count draws work duplicate word : SeedHubPrepWord) :
    Function.update (seedHubPrepTapes unread probes count draws work duplicate) 11 word =
      seedHubPrepTapes unread probes count draws work word := by
  funext port
  fin_cases port <;> rfl

private def seedHubPrepDimensionRun (n : ℕ) (rest : SeedHubPrepWord) :
    let dimension := encodeSteinerUnaryAllVertexCandidates n
    SeedHubPrepRun (seedHubPrepCfg (some .dimension) (seedHubPrepTapes (dimension ++ seedHubPrepDimensionEnd :: rest) [] [] [] [] []))
      (seedHubPrepCfg (some (.enumerate SeedHubPrepAll.main)) (seedHubPrepTapes rest [] dimension [] [] [])) (n+1) := by
  intro dimension
  let tally := steinerGraphSeedWordSymbol (some true)
  let tapes := seedHubPrepTapes (dimension ++ seedHubPrepDimensionEnd :: rest) [] [] [] [] []
  have run := seedHubPrepDimension.runUnary (host := seedHubPrepProgram) rfl tally n (seedHubPrepDimensionEnd :: rest)
    tapes rfl rfl rfl
  change SeedHubPrepRun (seedHubPrepCfg (some .dimension) tapes)
    (seedHubPrepCfg (some (.enumerate SeedHubPrepAll.main)) (Function.update
      (Function.update tapes 0 ((List.replicate n tally).reverse ++ [])) 10 rest)) _ at run
  simp only [tapes,seedHubPrepSetCount,seedHubPrepSetUnread,List.reverse_replicate,List.append_nil] at run
  have same : List.replicate n tally = dimension := rfl
  rwa [same] at run

private def seedHubPrepConfigAt {K L S : Type} [DecidableEq K] (port : K) (register : S)
    (label : Option L) (word : SeedHubPrepWord) : TM2.Cfg (fun _ : K => SeedHubPrepSymbol) L S :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def seedHubPrepMount {K L S : Type} [DecidableEq K]
    (slot : K ↪ Fin 12) (inputPort outputPort : K) (base : L → StackMachineTag.Program K SeedHubPrepSymbol L S)
    (tag : StackMachineTag SeedHubPrepSymbol SeedHubPrepSymbol L SeedHubPrepLabel S SeedHubPrepRegister)
    (write : tag.writeSymbol = id) (entry : L) (register : S) (regEq : tag.writeRegister register = seedHubPrepInitial)
    (ret : SeedHubPrepLabel) (extra : SeedHubPrepTapes) (vacant : ∀ k, extra (slot k) = [])
    (on : ∀ label, seedHubPrepProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label))) {input output : SeedHubPrepWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (seedHubPrepConfigAt inputPort register (some entry) input)
      (some (seedHubPrepConfigAt outputPort register none output)) ticks) :
    SeedHubPrepRun (seedHubPrepCfg (some (tag.writeLabel entry)) (Function.update extra (slot inputPort) input))
      (seedHubPrepCfg (some ret) (Function.update extra (slot outputPort) output)) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (seedHubPrepConfigAt inputPort register (some entry) input) inputPort input (tag.writeLabel entry)
    seedHubPrepInitial rfl regEq (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (seedHubPrepConfigAt outputPort register none output) outputPort output ret
    seedHubPrepInitial rfl regEq (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret extra on run
  rw [start,stop] at lifted
  exact lifted

private noncomputable def seedHubPrepEnumerate (n : ℕ) (rest : SeedHubPrepWord) :
    let dimension := encodeSteinerUnaryAllVertexCandidates n
    let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    SeedHubPrepRun (seedHubPrepCfg (some (.enumerate SeedHubPrepAll.main)) (seedHubPrepTapes rest [] dimension [] [] []))
      (seedHubPrepCfg (some (.draws SeedHubPrepDraw.main)) (seedHubPrepTapes rest probes [] [] [] [])) (5*n^2+2*n+3) := by
  intro dimension probes
  let extra := seedHubPrepTapes rest [] [] [] [] []
  have vacant (port : Fin 3) : extra (seedHubPrepAllSlots port) = [] := by fin_cases port <;> rfl
  have lifted := seedHubPrepMount seedHubPrepAllSlots SeedHubPrepAll.k₀ SeedHubPrepAll.k₁ SeedHubPrepAll.m
    seedHubPrepAllTag rfl SeedHubPrepAll.main SeedHubPrepAll.initialState rfl (.draws SeedHubPrepDraw.main)
    extra vacant (fun _ => rfl) (steinerUnaryAllVertexCandidatesMachine_run n)
  change SeedHubPrepRun (seedHubPrepCfg (some (.enumerate SeedHubPrepAll.main)) (Function.update extra 0 dimension))
    (seedHubPrepCfg (some (.draws SeedHubPrepDraw.main)) (Function.update extra 8 probes)) _ at lifted
  simpa only [extra,seedHubPrepSetCount,seedHubPrepSetProbes] using lifted

private theorem seedHubPrepDrawTapes (probes suffix draws : SeedHubPrepWord) :
    StackIndexEmbedding.tapesAt seedHubPrepDrawSlots (fun k => ((![suffix,[],draws,[]] : Fin 4 → SeedHubPrepWord) k).map id)
      (seedHubPrepTapes [] probes [] [] [] []) = seedHubPrepTapes suffix probes [] draws [] [] := by
  funext port
  by_cases used : ∃ k, seedHubPrepDrawSlots k = port
  · obtain ⟨k,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id]
    fin_cases k <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun k eq => used ⟨k,eq⟩)]
    have passive : port ≠ 10 := fun h => used ⟨0,h.symm⟩
    have clean : port ≠ 2 := fun h => used ⟨2,h.symm⟩
    simp only [seedHubPrepTapes,passive,clean,ite_false,ite_self]

private noncomputable def seedHubPrepReadDraws {n : ℕ} (draws : List (Fin n × ℕ)) (probes suffix : SeedHubPrepWord) :
    let input := encodeSteinerUnarySeedHubRanks draws suffix
    let output := encodeSteinerUnaryIntervalVertexSummary (draws.map Prod.fst)
    SeedHubPrepRun (seedHubPrepCfg (some (.draws SeedHubPrepDraw.main)) (seedHubPrepTapes input probes [] [] [] []))
      (seedHubPrepCfg (some .copyProbes) (seedHubPrepTapes suffix probes [] output [] []))
      (6*(encodeSteinerSeedIndexUnaryField draws).length+5) := by
  intro input output
  let extra := seedHubPrepTapes [] probes [] [] [] []
  have vacant (port : Fin 4) : extra (seedHubPrepDrawSlots port) = [] := by fin_cases port <;> rfl
  have initial := StackIndexEmbedding.mountedReturn_singleton seedHubPrepDrawSlots seedHubPrepDrawTag .copyProbes extra vacant
    rfl (initList SeedHubPrepDraw input) SeedHubPrepDraw.k₀ input (.draws SeedHubPrepDraw.main) seedHubPrepInitial rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run seedHubPrepDrawSlots seedHubPrepDrawTag .copyProbes extra
    (base := SeedHubPrepDraw.m) (host := seedHubPrepProgram) (fun _ => rfl) (steinerUnarySeedHubCandidatesMachine_run draws suffix)
  rw [initial] at lifted
  have final : (StackIndexEmbedding.mountedReturn seedHubPrepDrawSlots seedHubPrepDrawTag .copyProbes extra
      (⟨none,SeedHubPrepDraw.initialState,![suffix,[],output,[]]⟩ : SeedHubPrepDraw.Cfg)) =
      seedHubPrepCfg (some .copyProbes) (seedHubPrepTapes suffix probes [] output [] []) := by
    exact congrArg (TM2.Cfg.mk (some SeedHubPrepLabel.copyProbes) seedHubPrepInitial) (seedHubPrepDrawTapes probes suffix output)
  change SeedHubPrepRun (seedHubPrepCfg (some (.draws SeedHubPrepDraw.main)) (Function.update extra 10 input))
    (StackIndexEmbedding.mountedReturn seedHubPrepDrawSlots seedHubPrepDrawTag .copyProbes extra
      (⟨none,SeedHubPrepDraw.initialState,![suffix,[],output,[]]⟩ : SeedHubPrepDraw.Cfg)) _ at lifted
  rw [final] at lifted
  simpa only [extra,seedHubPrepSetUnread] using lifted

private noncomputable def seedHubPrepAssemble (probes draws suffix : SeedHubPrepWord) :
    let word := draws ++ seedHubPrepTableEnd :: (probes ++ seedHubPrepBoundary :: probes)
    SeedHubPrepRun (seedHubPrepCfg (some .copyProbes) (seedHubPrepTapes suffix probes [] draws [] []))
      (seedHubPrepCfg (some (.order SeedHubPrepOrder.main)) (seedHubPrepTapes suffix word [] [] [] []))
      (3*probes.length+2*draws.length+6) := by
  intro word
  let start := seedHubPrepTapes suffix probes [] draws [] []
  let withCopy := seedHubPrepTapes suffix probes [] draws [] probes.reverse
  let separated := seedHubPrepBoundary :: probes
  let marked := seedHubPrepTapes suffix separated [] draws [] probes.reverse
  let header := seedHubPrepTableEnd :: (probes ++ separated)
  let withHeader := seedHubPrepTapes suffix header [] draws [] []
  let reversed := seedHubPrepTapes suffix header [] [] draws.reverse []
  have copied := seedHubPrepCopy.run (host := seedHubPrepProgram) rfl rfl probes start rfl rfl
  change SeedHubPrepRun (seedHubPrepCfg (some .copyProbes) start)
    (seedHubPrepCfg (some .probeBoundary) (Function.update start 11 (probes.reverse ++ []))) _ at copied
  simp only [start,seedHubPrepSetDuplicate,List.append_nil] at copied
  have mark : SeedHubPrepRun (seedHubPrepCfg (some .probeBoundary) withCopy)
      (seedHubPrepCfg (some .duplicateProbes) marked) 1 := by
    apply seedHubPrepOne
    change some (seedHubPrepCfg (some .duplicateProbes) (Function.update withCopy 8 separated)) = _
    simp only [withCopy,marked,seedHubPrepSetProbes]
  have restore := seedHubPrepDuplicate.runAll (host := seedHubPrepProgram) rfl probes.reverse marked rfl rfl
  change SeedHubPrepRun (seedHubPrepCfg (some .duplicateProbes) marked)
    (seedHubPrepCfg (some .reverseDraws) (Function.update (Function.update marked 8
      (seedHubPrepTableEnd :: (probes.reverse.reverse ++ separated))) 11 [])) _ at restore
  simp only [marked,seedHubPrepSetProbes,seedHubPrepSetDuplicate,List.reverse_reverse,List.length_reverse] at restore
  have archive := seedHubPrepReverseDraws.runAll (host := seedHubPrepProgram) rfl draws withHeader rfl rfl
  change SeedHubPrepRun (seedHubPrepCfg (some .reverseDraws) withHeader)
    (seedHubPrepCfg (some .prependDraws) (Function.update (Function.update withHeader 3 (draws.reverse ++ [])) 2 [])) _ at archive
  simp only [withHeader,seedHubPrepSetWork,seedHubPrepSetDraws,List.append_nil] at archive
  have release := seedHubPrepPrepend.runAll (host := seedHubPrepProgram) rfl draws.reverse reversed rfl rfl
  change SeedHubPrepRun (seedHubPrepCfg (some .prependDraws) reversed)
    (seedHubPrepCfg (some (.order SeedHubPrepOrder.main)) (Function.update (Function.update reversed 8 (draws.reverse.reverse ++ header)) 3 [])) _ at release
  simp only [reversed,seedHubPrepSetProbes,seedHubPrepSetWork,List.reverse_reverse,List.length_reverse] at release
  have run := seedHubPrepThen (seedHubPrepThen (seedHubPrepThen (seedHubPrepThen copied mark) restore) archive) release
  convert run using 1
  omega

private noncomputable def seedHubPrepSort {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubPrepWord) :
    let input := encodeSteinerUnarySeedHubOrder draws
    let output := encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws)
    let size := input.length
    SeedHubPrepRun (seedHubPrepCfg (some (.order SeedHubPrepOrder.main)) (seedHubPrepTapes suffix input [] [] [] []))
      (seedHubPrepCfg (some .finish) (seedHubPrepTapes suffix output [] [] [] [])) (5*size^2+21*size+11) := by
  intro input output size
  let extra := seedHubPrepTapes suffix [] [] [] [] []
  have vacant (port : Fin 10) : extra (seedHubPrepOrderSlots port) = [] := by
    have low : (seedHubPrepOrderSlots port).val < 10 := port.isLt
    have off : seedHubPrepOrderSlots port ≠ 10 := fun h => by rw [h] at low; omega
    simp only [extra,seedHubPrepTapes,off,ite_false,ite_self]
  have lifted := seedHubPrepMount seedHubPrepOrderSlots SeedHubPrepOrder.k₀ SeedHubPrepOrder.k₁ SeedHubPrepOrder.m
    seedHubPrepOrderTag rfl SeedHubPrepOrder.main SeedHubPrepOrder.initialState rfl .finish
    extra vacant (fun _ => rfl) (steinerUnarySeedHubOrderMachine_run draws)
  change SeedHubPrepRun (seedHubPrepCfg (some (.order SeedHubPrepOrder.main)) (Function.update extra 8 input))
    (seedHubPrepCfg (some .finish) (Function.update extra 8 output)) _ at lifted
  simpa only [extra,seedHubPrepSetProbes] using lifted

private theorem seedHubPrepPreparedFrame {n : ℕ} (draws : List (Fin n × ℕ)) :
    encodeSteinerUnarySeedHubOrder draws = encodeSteinerUnaryIntervalVertexSummary (draws.map Prod.fst) ++
      seedHubPrepTableEnd :: (encodeSteinerUnaryIntervalVertexSummary (List.finRange n) ++ seedHubPrepBoundary ::
        encodeSteinerUnaryIntervalVertexSummary (List.finRange n)) := by
  let drawArcs := draws.map (fun draw => (draw.1,draw.1))
  let probes := (List.finRange n).map (fun v => (v,v))
  change ((encodeSteinerUnaryArcRows (drawArcs.map steinerUnaryArcValues) ++ some false ::
      encodeSteinerUnaryArcRows (probes.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol) ++
      seedHubPrepBoundary :: encodeSteinerUnaryIntervalVertexSummary (List.finRange n) = _
  simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  simp only [drawArcs,probes,encodeSteinerUnaryIntervalVertexSummary,encodeSteinerUnaryCutRowStream,List.map_map,Function.comp_def]
  rfl

private theorem seedHubPrepCountLength (n : ℕ) : (encodeSteinerUnaryAllVertexCandidates n).length = n := by
  change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length = n
  exact List.length_replicate

private theorem seedHubPrepAllLength (n : ℕ) :
    (encodeSteinerUnaryIntervalVertexSummary (List.finRange n)).length ≤ 2*n^2 := by
  rw [← steinerUnaryVertexRankCandidates_range,steinerUnaryVertexRankCandidates_length]
  exact Nat.mul_le_mul_left 2 (encodeSteinerUnaryVertexRanks_range_length_le n)

private theorem seedHubPrepDrawLength {n : ℕ} (draws : List (Fin n × ℕ)) :
    (encodeSteinerUnaryIntervalVertexSummary (draws.map Prod.fst)).length ≤ 2*(encodeSteinerSeedIndexUnaryField draws).length := by
  rw [← steinerUnaryVertexRankCandidates_vertices,steinerUnaryVertexRankCandidates_length]
  apply Nat.mul_le_mul_left 2
  simpa only [List.map_map,Function.comp_def,steinerUnarySeedHubRankAnswer] using steinerUnarySeedHubRankAnswer_length_le draws

private noncomputable def seedHubPrepFrameSize : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X^2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2

/-- Bound the native construction of the ordered query, then the quadratic membership and selection. -/
noncomputable def steinerUnarySeedHubPreparationClock : Polynomial ℕ :=
  Polynomial.C 5 * seedHubPrepFrameSize^2 + Polynomial.C 21 * seedHubPrepFrameSize +
    Polynomial.C 11 * Polynomial.X^2 + Polynomial.C 13 * Polynomial.X + Polynomial.C 27

set_option maxHeartbeats 1000000 in
/-- Return the exact ordered sample from the native hub field with the following fields preserved. -/
noncomputable def steinerUnarySeedHubPreparationMachine_run {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubPrepWord) :
    let input := encodeSteinerUnarySeedHubPreparation draws suffix
    let output := encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws)
    let prefixLength := (encodeSteinerUnarySeedHubPreparation draws []).length
    EvalsToInTime steinerUnarySeedHubPreparationMachine.step (initList steinerUnarySeedHubPreparationMachine input)
      (some ⟨none,seedHubPrepInitial,seedHubPrepTapes suffix output [] [] [] []⟩)
      (steinerUnarySeedHubPreparationClock.eval prefixLength) := by
  intro input output prefixLength
  let hub := encodeSteinerUnarySeedHubRanks draws suffix
  let hubSize := (encodeSteinerSeedIndexUnaryField draws).length
  let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let accepted := encodeSteinerUnaryIntervalVertexSummary (draws.map Prod.fst)
  let orderSize := (encodeSteinerUnarySeedHubOrder draws).length
  have opened := seedHubPrepDimensionRun n hub
  have enumerated := seedHubPrepEnumerate n hub
  have readDraws := seedHubPrepReadDraws draws probes suffix
  have prepared := seedHubPrepAssemble probes accepted suffix
  rw [← seedHubPrepPreparedFrame draws] at prepared
  have ordered := seedHubPrepSort draws suffix
  have halt : SeedHubPrepRun (seedHubPrepCfg (some .finish) (seedHubPrepTapes suffix output [] [] [] []))
      (seedHubPrepCfg none (seedHubPrepTapes suffix output [] [] [] [])) 1 := seedHubPrepOne rfl
  have joined := seedHubPrepThen (seedHubPrepThen (seedHubPrepThen (seedHubPrepThen (seedHubPrepThen
    opened enumerated) readDraws) prepared) ordered) halt
  change SeedHubPrepRun (seedHubPrepCfg (some .dimension) (seedHubPrepTapes input [] [] [] [] []))
    (seedHubPrepCfg none (seedHubPrepTapes suffix output [] [] [] []))
    (n+1+(5*n^2+2*n+3)+(6*hubSize+5)+(3*probes.length+2*accepted.length+6)+(5*orderSize^2+21*orderSize+11)+1) at joined
  have begin : seedHubPrepCfg (some .dimension) (seedHubPrepTapes input [] [] [] [] []) = initList SeedHubPrepHost input := by
    apply congrArg (TM2.Cfg.mk (some SeedHubPrepLabel.dimension) seedHubPrepInitial)
    funext port
    simp only [seedHubPrepTapes,ite_self]
    rfl
  rw [begin] at joined
  have inputSize : prefixLength = n+hubSize+2 := by
    simp only [prefixLength,encodeSteinerUnarySeedHubPreparation,encodeSteinerUnarySeedHubRanks,seedHubPrepCountLength,
      hubSize,List.length_append,List.length_cons,List.length_nil]
    omega
  have preparedSize : orderSize = accepted.length+2*probes.length+2 := by
    simp only [orderSize,seedHubPrepPreparedFrame,accepted,probes,List.length_append,List.length_cons]
    omega
  have allFit : probes.length ≤ 2*n^2 := seedHubPrepAllLength n
  have drawFit : accepted.length ≤ 2*hubSize := seedHubPrepDrawLength draws
  have countSquare : n^2 ≤ prefixLength^2 := Nat.pow_le_pow_left (by omega) _
  let bound := 4*prefixLength^2+2*prefixLength+2
  have fits : orderSize ≤ bound := by dsimp only [bound]; omega
  have orderSquare : orderSize^2 ≤ bound^2 := Nat.pow_le_pow_left fits _
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnarySeedHubPreparationClock,seedHubPrepFrameSize,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow]
  change _ ≤ 5*bound^2+21*bound+11*prefixLength^2+13*prefixLength+27
  omega

end OnlineReachabilityPreservers
