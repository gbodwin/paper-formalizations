import OnlineReachabilityPreservers.SteinerUnaryLateIntervalDecodedMachine
import OnlineReachabilityPreservers.SteinerUnaryLateThresholdFrameMachine

/-! Compute the paper's cutoff before routing from the original graph and native hub field. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PaperLateSymbol := SteinerGraphSeedStartSymbol
private abbrev PaperLateWord := List PaperLateSymbol
private abbrev PaperLateDimension := steinerUnaryLateGraphDimensionMachine
private abbrev PaperLateThreshold := steinerUnaryLateThresholdFrameMachine
private abbrev PaperLateDecoded := steinerUnaryLateIntervalDecodedMachine
private def paperLateDivider : PaperLateSymbol := steinerGraphSeedEarlyDivider
private def paperLateHubEnd : PaperLateSymbol := steinerSeedIndexFieldEnd false

/-- Supply the original graph, the decoder's hub field and the original request. -/
def encodeSteinerUnaryLateIntervalPaperCutoff {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (draws : List (Fin n × ℕ)) (suffix : PaperLateWord) : PaperLateWord :=
  encodeSteinerUnaryLateGraphDimension graph
    (encodeSteinerUnarySeedHubRanks draws (steinerUnaryOriginalLateDemand demand ++ paperLateDivider :: suffix))

private instance : DecidableEq PaperLateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PaperLateSymbol := PaperLateDecoded.Γk₀Fin
private instance : Fintype PaperLateDimension.Λ := PaperLateDimension.ΛFin
private instance : Fintype PaperLateDimension.σ := PaperLateDimension.σFin
private instance : Fintype PaperLateThreshold.Λ := PaperLateThreshold.ΛFin
private instance : Fintype PaperLateThreshold.σ := PaperLateThreshold.σFin
private instance : Fintype PaperLateDecoded.Λ := PaperLateDecoded.ΛFin
private instance : Fintype PaperLateDecoded.σ := PaperLateDecoded.σFin

private inductive PaperLateTransfer where
  | stageCount | saveHub | saveDemand | reverseThreshold | prependThreshold | prependDemand | prependHub | prependGraph
  deriving DecidableEq

private instance : Fintype PaperLateTransfer where
  elems := {.stageCount,.saveHub,.saveDemand,.reverseThreshold,.prependThreshold,.prependDemand,.prependHub,.prependGraph}
  complete phase := by cases phase <;> decide

private inductive PaperLateLabel where
  | dimension (state : PaperLateDimension.Λ)
  | thresholdStart
  | threshold (state : PaperLateThreshold.Λ)
  | clearCount
  | transfer (phase : PaperLateTransfer)
  | mark (phase : PaperLateTransfer)
  | decoded (state : PaperLateDecoded.Λ)
  | finish
  deriving Fintype

private abbrev PaperLateRegister := Option PaperLateSymbol × PaperLateDimension.σ × PaperLateThreshold.σ × PaperLateDecoded.σ
private abbrev PaperLateCode := StackMachineTag.Program (Fin 54) PaperLateSymbol PaperLateLabel PaperLateRegister
private def paperLateInitial : PaperLateRegister := (none,PaperLateDimension.initialState,PaperLateThreshold.initialState,PaperLateDecoded.initialState)
private def paperLateRecord (symbol : Option PaperLateSymbol) : PaperLateRegister := (symbol,paperLateInitial.2)

private def paperLateDimensionSlots : Fin 4 ↪ Fin 54 where
  toFun port := ⟨48+port.val,by have below := port.isLt; omega⟩
  inj' := by
    intro a b same
    have equal := congrArg Fin.val same
    apply Fin.ext
    change 48+a.val = 48+b.val at equal
    omega

private def paperLateThresholdSlots : Fin 13 ↪ Fin 54 where
  toFun port := if port=12 then 52 else Fin.castLE (by decide : 13 ≤ 54) port
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def paperLateDecodedSlots : Fin 54 ↪ Fin 54 := Function.Embedding.refl _

private def paperLateDimensionTag : StackMachineTag PaperLateSymbol PaperLateSymbol
    PaperLateDimension.Λ PaperLateLabel PaperLateDimension.σ PaperLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .dimension
  writeRegister register := (none,register,paperLateInitial.2.2)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def paperLateThresholdTag : StackMachineTag PaperLateSymbol PaperLateSymbol
    PaperLateThreshold.Λ PaperLateLabel PaperLateThreshold.σ PaperLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .threshold
  writeRegister register := (none,paperLateInitial.2.1,register,paperLateInitial.2.2.2)
  readRegister register := register.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def paperLateDecodedTag : StackMachineTag PaperLateSymbol PaperLateSymbol
    PaperLateDecoded.Λ PaperLateLabel PaperLateDecoded.σ PaperLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .decoded
  writeRegister register := (none,paperLateInitial.2.1,paperLateInitial.2.2.1,register)
  readRegister register := register.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def paperLateMove (source destination : Fin 54) (apart : source ≠ destination) (delimiter : Option PaperLateSymbol)
    (phase : PaperLateTransfer) (after : PaperLateLabel) : StackPrefixMove (Fin 54) PaperLateSymbol PaperLateLabel PaperLateRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .transfer phase
  after := some after
  initial := paperLateInitial
  record := paperLateRecord
  read := Prod.fst
  read_record _ := rfl

private def paperLatePart (phase : PaperLateTransfer) : StackPrefixMove (Fin 54) PaperLateSymbol PaperLateLabel PaperLateRegister :=
  match phase with
  | .stageCount => paperLateMove 50 52 (by decide) none phase (.threshold PaperLateThreshold.main)
  | .saveHub => paperLateMove 48 51 (by decide) (some paperLateHubEnd) phase (.transfer .saveDemand)
  | .saveDemand => paperLateMove 48 50 (by decide) (some paperLateDivider) phase (.transfer .reverseThreshold)
  | .reverseThreshold => paperLateMove 52 53 (by decide) none phase (.transfer .prependThreshold)
  | .prependThreshold => paperLateMove 53 48 (by decide) none phase (.mark .prependDemand)
  | .prependDemand => paperLateMove 50 48 (by decide) none phase (.mark .prependHub)
  | .prependHub => paperLateMove 51 48 (by decide) none phase (.mark .prependGraph)
  | .prependGraph => paperLateMove 49 48 (by decide) none phase (.decoded PaperLateDecoded.main)

private def paperLateMark : PaperLateTransfer → PaperLateSymbol
  | .prependHub => paperLateHubEnd
  | _ => paperLateDivider

private def paperLateNext (label : PaperLateLabel) : PaperLateCode := load (fun _ => paperLateInitial) (goto fun _ => label)

private def paperLateProgram : PaperLateLabel → PaperLateCode
  | .dimension state => StackIndexEmbedding.statement paperLateDimensionSlots
      (paperLateDimensionTag.returningStatement .thresholdStart (PaperLateDimension.m state))
  | .thresholdStart => push 52 (fun _ => paperLateDivider) (goto fun _ => .transfer .stageCount)
  | .threshold state => StackIndexEmbedding.statement paperLateThresholdSlots
      (paperLateThresholdTag.returningStatement .clearCount (PaperLateThreshold.m state))
  | .clearCount => pop 51 (fun _ => paperLateRecord) <| branch (fun r => r.1.isSome)
      (paperLateNext .clearCount) (paperLateNext (.transfer .saveHub))
  | .transfer phase => (paperLatePart phase).code
  | .mark phase => push 48 (fun _ => paperLateMark phase) (goto fun _ => .transfer phase)
  | .decoded state => StackIndexEmbedding.statement paperLateDecodedSlots
      (paperLateDecodedTag.returningStatement .finish (PaperLateDecoded.m state))
  | .finish => halt

/-- Use the actual graph dimension to compute the threshold before running native late interval routing. -/
abbrev steinerUnaryLateIntervalPaperCutoffMachine : FinTM2 where
  K := Fin 54
  k₀ := 48
  k₁ := 48
  Γ _ := PaperLateSymbol
  Λ := PaperLateLabel
  main := .dimension PaperLateDimension.main
  σ := PaperLateRegister
  initialState := paperLateInitial
  m := paperLateProgram

private abbrev PaperLateHost := steinerUnaryLateIntervalPaperCutoffMachine
private abbrev PaperLateTapes := Fin 54 → PaperLateWord
private def paperLateTapes (live graph demand hub quota work : PaperLateWord) : PaperLateTapes :=
  fun port => if port=48 then live else if port=49 then graph else if port=50 then demand
    else if port=51 then hub else if port=52 then quota else if port=53 then work else []

private def paperLateCfg (label : Option PaperLateLabel) (tapes : PaperLateTapes) : PaperLateHost.Cfg :=
  ⟨label,paperLateInitial,tapes⟩
private abbrev PaperLateRun (first last : PaperLateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PaperLateHost.step first (some last) ticks

private def paperLateOne {first last : PaperLateHost.Cfg} (step : PaperLateHost.step first = some last) :
    PaperLateRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def paperLateThen {first middle last : PaperLateHost.Cfg} {x y : ℕ}
    (before : PaperLateRun first middle x) (after : PaperLateRun middle last y) : PaperLateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem paperLateSetLive (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 48 word = paperLateTapes word graph demand hub quota work := by
  funext port
  by_cases active : port = 48
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]
private theorem paperLateSetGraph (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 49 word = paperLateTapes live word demand hub quota work := by
  funext port
  by_cases active : port = 49
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]
private theorem paperLateSetDemand (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 50 word = paperLateTapes live graph word hub quota work := by
  funext port
  by_cases active : port = 50
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]
private theorem paperLateSetHub (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 51 word = paperLateTapes live graph demand word quota work := by
  funext port
  by_cases active : port = 51
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]
private theorem paperLateSetQuota (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 52 word = paperLateTapes live graph demand hub word work := by
  funext port
  by_cases active : port = 52
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]
private theorem paperLateSetWork (live graph demand hub quota work word : PaperLateWord) :
    Function.update (paperLateTapes live graph demand hub quota work) 53 word = paperLateTapes live graph demand hub quota word := by
  funext port
  by_cases active : port = 53
  · subst port; rfl
  · simp only [paperLateTapes,Function.update_apply,active,ite_false]

private theorem paperLateSingle (word : PaperLateWord) :
    paperLateTapes word [] [] [] [] [] = fun port => if port=48 then word else [] := by
  funext port
  simp only [paperLateTapes,ite_self]

private theorem paperLatePartAgain (phase : PaperLateTransfer) : (paperLatePart phase).again = .transfer phase := by
  cases phase <;> rfl
private theorem paperLatePartInitial (phase : PaperLateTransfer) : (paperLatePart phase).initial = paperLateInitial := by
  cases phase <;> rfl
private theorem paperLatePartInsert (phase : PaperLateTransfer) : (paperLatePart phase).insert = [] := by
  cases phase <;> rfl

private def paperLateMoveAll (phase : PaperLateTransfer) (word : PaperLateWord) (tapes : PaperLateTapes)
    (whole : (paperLatePart phase).delimiter = none) (shape : tapes (paperLatePart phase).source = word) :
    let part := paperLatePart phase
    PaperLateRun (paperLateCfg (some (.transfer phase)) tapes)
      (paperLateCfg part.after (Function.update (Function.update tapes part.destination
        (word.reverse++tapes part.destination)) part.source [])) (word.length+1) := by
  intro part
  have on : paperLateProgram part.again = part.code := by rw [paperLatePartAgain]; rfl
  have run := part.runAll (host := paperLateProgram) on word tapes shape whole
  simpa only [part,paperLatePartAgain,paperLatePartInitial,paperLatePartInsert,StackPrefixMove.afterTapes,
    List.nil_append,List.tail_nil,paperLateCfg,PaperLateRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalPaperCutoffMachine] using run

private def paperLateCut (phase : PaperLateTransfer) (word rest : PaperLateWord) (tapes : PaperLateTapes)
    (delimiter : PaperLateSymbol) (mark : (paperLatePart phase).delimiter = some delimiter)
    (shape : tapes (paperLatePart phase).source = word ++ delimiter :: rest) (safe : delimiter ∉ word) :
    let part := paperLatePart phase
    PaperLateRun (paperLateCfg (some (.transfer phase)) tapes)
      (paperLateCfg part.after (Function.update (Function.update tapes part.destination
        (word.reverse++tapes part.destination)) part.source rest)) (word.length+1) := by
  intro part
  have on : paperLateProgram part.again = part.code := by rw [paperLatePartAgain]; rfl
  have cut : part.delimiter = some delimiter := mark
  have keep (symbol : PaperLateSymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,cut]
    exact decide_eq_true fun equal => safe (Option.some.inj equal ▸ member)
  have stop : part.accept (some delimiter) = false := by
    simp only [StackPrefixMove.accept,cut,ne_eq,not_true_eq_false,decide_false]
  have run := part.run (host := paperLateProgram) on word (delimiter::rest) tapes shape keep stop
  simpa only [part,paperLatePartAgain,paperLatePartInitial,paperLatePartInsert,StackPrefixMove.afterTapes,
    List.nil_append,List.tail_cons,paperLateCfg,PaperLateRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalPaperCutoffMachine] using run

private def paperLateMarkRun (phase : PaperLateTransfer) (live graph demand hub quota work : PaperLateWord) :
    PaperLateRun (paperLateCfg (some (.mark phase)) (paperLateTapes live graph demand hub quota work))
      (paperLateCfg (some (.transfer phase)) (paperLateTapes (paperLateMark phase::live) graph demand hub quota work)) 1 := by
  apply paperLateOne
  change some (paperLateCfg (some (.transfer phase))
    (Function.update (paperLateTapes live graph demand hub quota work) 48 (paperLateMark phase::live))) = _
  rw [paperLateSetLive]

private theorem paperLateMountedTapes {K : Type} [DecidableEq K] (slot : K ↪ Fin 54) (inner : K → PaperLateWord)
    (extra expected : PaperLateTapes) (used : ∀ port, inner port = expected (slot port))
    (unused : ∀ port, (∀ i, slot i ≠ port) → extra port = expected port) :
    StackIndexEmbedding.tapesAt slot (fun port => (inner port).map id) extra = expected := by
  funext port
  by_cases embedded : ∃ i, slot i = port
  · obtain ⟨i,rfl⟩ := embedded
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,used]
  · have outside : ∀ i, slot i ≠ port := fun i eq => embedded ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,unused port outside]

private noncomputable def paperLateReadGraph {n : ℕ} (graph : List (Fin n × Fin n)) (trailer : PaperLateWord) :
    let input := encodeSteinerUnaryLateGraphDimension graph trailer
    let archive := (steinerUnaryOriginalLateGraph graph).reverse
    let count := encodeSteinerUnaryAllVertexCandidates n
    PaperLateRun (paperLateCfg (some (.dimension PaperLateDimension.main)) (paperLateTapes input [] [] [] [] []))
      (paperLateCfg (some .thresholdStart) (paperLateTapes trailer archive count count [] []))
      ((steinerUnaryOriginalLateGraph graph).length+1) := by
  intro input archive count
  let blank : PaperLateTapes := fun _ => []
  let entry : PaperLateLabel := .dimension PaperLateDimension.main
  let body : Fin 4 → PaperLateWord := ![trailer,archive,count,count]
  have start := StackIndexEmbedding.mountedReturn_singleton paperLateDimensionSlots paperLateDimensionTag .thresholdStart
    blank (fun _ => rfl) rfl (initList PaperLateDimension input) PaperLateDimension.k₀ input entry
    paperLateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run paperLateDimensionSlots paperLateDimensionTag .thresholdStart blank
    (base := PaperLateDimension.m) (host := paperLateProgram) (fun _ => rfl) (steinerUnaryLateGraphDimensionMachine_run graph trailer)
  rw [start] at run
  have initial : Function.update blank 48 input = paperLateTapes input [] [] [] [] [] := by
    rw [paperLateSingle]
    exact funext (Function.update_apply blank 48 input)
  have saved : StackIndexEmbedding.tapesAt paperLateDimensionSlots (fun port => (body port).map id) blank =
      paperLateTapes trailer archive count count [] [] := by
    refine paperLateMountedTapes _ _ _ _ ?_ ?_
    · intro port
      fin_cases port <;> rfl
    · intro port outside
      have offLive : port ≠ 48 := fun eq => outside 0 eq.symm
      have offGraph : port ≠ 49 := fun eq => outside 1 eq.symm
      have offFirst : port ≠ 50 := fun eq => outside 2 eq.symm
      have offSecond : port ≠ 51 := fun eq => outside 3 eq.symm
      simp only [blank,paperLateTapes,offLive,offGraph,offFirst,offSecond,ite_false,ite_self]
  have final : StackIndexEmbedding.mountedReturn paperLateDimensionSlots paperLateDimensionTag .thresholdStart blank
      (⟨none,PaperLateDimension.initialState,body⟩ : PaperLateDimension.Cfg) =
      paperLateCfg (some .thresholdStart) (paperLateTapes trailer archive count count [] []) :=
    congrArg (TM2.Cfg.mk (some PaperLateLabel.thresholdStart) paperLateInitial) saved
  change EvalsToInTime PaperLateHost.step ⟨some entry,paperLateInitial,Function.update blank 48 input⟩
    (some (StackIndexEmbedding.mountedReturn paperLateDimensionSlots paperLateDimensionTag .thresholdStart blank
      (⟨none,PaperLateDimension.initialState,body⟩ : PaperLateDimension.Cfg))) _ at run
  simpa only [initial,final,paperLateCfg] using run

private theorem paperLateCountLength (n : ℕ) : (encodeSteinerUnaryAllVertexCandidates n).length = n := by
  change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length = n
  exact List.length_replicate

private def paperLateStageCount (n : ℕ) (live graph : PaperLateWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    let word := encodeSteinerUnaryLateThresholdFrame n []
    PaperLateRun (paperLateCfg (some .thresholdStart) (paperLateTapes live graph count count [] []))
      (paperLateCfg (some (.threshold PaperLateThreshold.main)) (paperLateTapes live graph [] count word [])) (n+2) := by
  intro count word
  let tapes := paperLateTapes live graph count count [] []
  let marked := paperLateTapes live graph count count [paperLateDivider] []
  have put : PaperLateRun (paperLateCfg (some .thresholdStart) tapes)
      (paperLateCfg (some (.transfer .stageCount)) marked) 1 := by
    apply paperLateOne
    change some (paperLateCfg (some (.transfer .stageCount)) (Function.update tapes 52 [paperLateDivider])) = _
    simp only [tapes,marked,paperLateSetQuota]
  have stage := paperLateMoveAll .stageCount count marked rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .stageCount)) marked)
    (paperLateCfg (some (.threshold PaperLateThreshold.main)) (Function.update (Function.update marked 52
      (count.reverse++[paperLateDivider])) 50 [])) _ at stage
  have reverse : count.reverse = count := by
    change (List.replicate n (steinerGraphSeedWordSymbol (some true))).reverse = _
    exact List.reverse_replicate
  have shape : count ++ [paperLateDivider] = word := rfl
  simp only [marked,paperLateSetQuota,paperLateSetDemand,reverse,shape,show count.length=n from paperLateCountLength n] at stage
  simpa only [show 1+(n+1)=n+2 by omega] using paperLateThen put stage

private noncomputable def paperLateComputeThreshold (n : ℕ) (live graph : PaperLateWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    let input := encodeSteinerUnaryLateThresholdFrame n []
    let output := steinerUnaryLateThresholdFrameAnswer n []
    PaperLateRun (paperLateCfg (some (.threshold PaperLateThreshold.main)) (paperLateTapes live graph [] count input []))
      (paperLateCfg (some .clearCount) (paperLateTapes live graph [] count output []))
      (steinerUnaryThinThresholdMachine_polytime.time.eval n+2*n+3) := by
  intro count input output
  let extra := paperLateTapes live graph [] count [] []
  have vacant (port : Fin 13) : extra (paperLateThresholdSlots port) = [] := by fin_cases port <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton paperLateThresholdSlots paperLateThresholdTag .clearCount extra vacant
    rfl (initList PaperLateThreshold input) PaperLateThreshold.k₀ input (.threshold PaperLateThreshold.main)
    paperLateInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton paperLateThresholdSlots paperLateThresholdTag .clearCount extra vacant
    rfl (haltList PaperLateThreshold output) PaperLateThreshold.k₁ output .clearCount paperLateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run paperLateThresholdSlots paperLateThresholdTag .clearCount extra
    (base := PaperLateThreshold.m) (host := paperLateProgram) (fun _ => rfl) (steinerUnaryLateThresholdFrameMachine_run n [])
  rw [start,stop] at run
  change PaperLateRun (paperLateCfg (some (.threshold PaperLateThreshold.main)) (Function.update extra 52 input))
    (paperLateCfg (some .clearCount) (Function.update extra 52 output)) _ at run
  simpa only [extra,paperLateSetQuota] using run

private def paperLateDrain (word live graph quota : PaperLateWord) :
    PaperLateRun (paperLateCfg (some .clearCount) (paperLateTapes live graph [] word quota []))
      (paperLateCfg (some (.transfer .saveHub)) (paperLateTapes live graph [] [] quota [])) (word.length+1) := by
  induction word with
  | nil =>
    apply paperLateOne
    change some (paperLateCfg (some (.transfer .saveHub)) (Function.update (paperLateTapes live graph [] [] quota []) 51 [])) = _
    rw [paperLateSetHub]
  | cons symbol word previous =>
    have one : PaperLateRun (paperLateCfg (some .clearCount) (paperLateTapes live graph [] (symbol::word) quota []))
        (paperLateCfg (some .clearCount) (paperLateTapes live graph [] word quota [])) 1 := by
      apply paperLateOne
      change some (paperLateCfg (some .clearCount) (Function.update (paperLateTapes live graph [] (symbol::word) quota []) 51 word)) = _
      rw [paperLateSetHub]
    simpa only [List.length_cons,Nat.add_comm 1] using paperLateThen one previous

private theorem paperLateHubSafe {n : ℕ} (draws : List (Fin n × ℕ)) : paperLateHubEnd ∉ encodeSteinerSeedIndexUnaryField draws := by
  intro member
  unfold encodeSteinerSeedIndexUnaryField at member
  rcases List.mem_flatMap.mp member with ⟨draw,_,code⟩
  let tally := steinerGraphSeedWordSymbol (some true)
  let ending := steinerGraphSeedWordSymbol none
  let rowEnd : PaperLateSymbol := .inr (.inr (.inl false))
  have separateTally : tally ≠ paperLateHubEnd := by decide
  have separateEnd : ending ≠ paperLateHubEnd := by decide
  have separateRow : rowEnd ≠ paperLateHubEnd := by decide
  change paperLateHubEnd ∈ List.replicate draw.1.val tally ++ ending :: (List.replicate draw.2 ending ++ [rowEnd]) at code
  rcases List.mem_append.mp code with tallies | remainder
  · exact separateTally (List.eq_of_mem_replicate tallies).symm
  rcases List.mem_cons.mp remainder with equal | excess
  · exact separateEnd equal.symm
  rcases List.mem_append.mp excess with lost | row
  · exact separateEnd (List.eq_of_mem_replicate lost).symm
  · exact separateRow (List.mem_singleton.mp row).symm

private theorem paperLateFieldSafe (n : ℕ) :
    paperLateDivider ∉ encodeSteinerUnaryAllVertexCandidates n ++ [steinerGraphSeedWordSymbol none] := by
  intro member
  rcases List.mem_append.mp member with tallies | ending
  · change paperLateDivider ∈ List.replicate n (steinerGraphSeedWordSymbol (some true)) at tallies
    have equal := List.eq_of_mem_replicate tallies
    cases equal
  · have equal := List.mem_singleton.mp ending
    cases equal

private theorem paperLateDemandSafe {n : ℕ} (demand : Fin n × Fin n) : paperLateDivider ∉ steinerUnaryOriginalLateDemand demand := by
  intro member
  change paperLateDivider ∈ (encodeSteinerUnaryAllVertexCandidates demand.1.val ++ [steinerGraphSeedWordSymbol none]) ++
    (encodeSteinerUnaryAllVertexCandidates demand.2.val ++ [steinerGraphSeedWordSymbol none]) at member
  rcases List.mem_append.mp member with source | target
  · exact paperLateFieldSafe demand.1.val source
  · exact paperLateFieldSafe demand.2.val target

private def paperLateReadRequest (hub demand graph quota suffix : PaperLateWord)
    (safeHub : paperLateHubEnd ∉ hub) (safeDemand : paperLateDivider ∉ demand) :
    let live := hub ++ paperLateHubEnd :: (demand ++ paperLateDivider :: suffix)
    PaperLateRun (paperLateCfg (some (.transfer .saveHub)) (paperLateTapes live graph [] [] quota []))
      (paperLateCfg (some (.transfer .reverseThreshold)) (paperLateTapes suffix graph demand.reverse hub.reverse quota []))
      (hub.length+demand.length+2) := by
  intro live
  let request := demand ++ paperLateDivider :: suffix
  let first := paperLateTapes live graph [] [] quota []
  let afterHub := paperLateTapes request graph [] hub.reverse quota []
  have saveHub := paperLateCut .saveHub hub request first paperLateHubEnd rfl rfl safeHub
  change PaperLateRun (paperLateCfg (some (.transfer .saveHub)) first)
    (paperLateCfg (some (.transfer .saveDemand)) (Function.update (Function.update first 51 (hub.reverse++[])) 48 request)) _ at saveHub
  simp only [first,paperLateSetHub,paperLateSetLive,List.append_nil] at saveHub
  have saveDemand := paperLateCut .saveDemand demand suffix afterHub paperLateDivider rfl rfl safeDemand
  change PaperLateRun (paperLateCfg (some (.transfer .saveDemand)) afterHub)
    (paperLateCfg (some (.transfer .reverseThreshold))
      (Function.update (Function.update afterHub 50 (demand.reverse++[])) 48 suffix)) _ at saveDemand
  simp only [afterHub,paperLateSetDemand,paperLateSetLive,List.append_nil] at saveDemand
  simpa only [show hub.length+1+(demand.length+1) = hub.length+demand.length+2 by omega] using paperLateThen saveHub saveDemand

private def paperLateAssemble (graph hub demand quota suffix : PaperLateWord) :
    let whole := graph ++ paperLateDivider :: (hub ++ paperLateHubEnd :: (demand ++ paperLateDivider :: (quota ++ suffix)))
    PaperLateRun (paperLateCfg (some (.transfer .reverseThreshold))
      (paperLateTapes suffix graph.reverse demand.reverse hub.reverse quota []))
      (paperLateCfg (some (.decoded PaperLateDecoded.main)) (paperLateTapes whole [] [] [] [] []))
      (2*quota.length+demand.length+hub.length+graph.length+8) := by
  intro whole
  let initial := paperLateTapes suffix graph.reverse demand.reverse hub.reverse quota []
  let reversed := paperLateTapes suffix graph.reverse demand.reverse hub.reverse [] quota.reverse
  let withQuota := quota ++ suffix
  let withDemand := demand ++ paperLateDivider :: withQuota
  let withHub := hub ++ paperLateHubEnd :: withDemand
  let markedDemand := paperLateTapes (paperLateDivider::withQuota) graph.reverse demand.reverse hub.reverse [] []
  let markedHub := paperLateTapes (paperLateHubEnd::withDemand) graph.reverse [] hub.reverse [] []
  let markedGraph := paperLateTapes (paperLateDivider::withHub) graph.reverse [] [] [] []
  have reverse := paperLateMoveAll .reverseThreshold quota initial rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .reverseThreshold)) initial)
    (paperLateCfg (some (.transfer .prependThreshold)) (Function.update (Function.update initial 53 (quota.reverse++[])) 52 [])) _ at reverse
  simp only [initial,paperLateSetWork,paperLateSetQuota,List.append_nil] at reverse
  have prepend := paperLateMoveAll .prependThreshold quota.reverse reversed rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .prependThreshold)) reversed)
    (paperLateCfg (some (.mark .prependDemand)) (Function.update (Function.update reversed 48 (quota.reverse.reverse++suffix)) 53 [])) _ at prepend
  simp only [reversed,paperLateSetLive,paperLateSetWork,List.reverse_reverse,List.length_reverse] at prepend
  have markDemand := paperLateMarkRun .prependDemand withQuota graph.reverse demand.reverse hub.reverse [] []
  have loadDemand := paperLateMoveAll .prependDemand demand.reverse markedDemand rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .prependDemand)) markedDemand)
    (paperLateCfg (some (.mark .prependHub)) (Function.update (Function.update markedDemand 48
      (demand.reverse.reverse++paperLateDivider::withQuota)) 50 [])) _ at loadDemand
  simp only [markedDemand,paperLateSetLive,paperLateSetDemand,List.reverse_reverse,List.length_reverse] at loadDemand
  have markHub := paperLateMarkRun .prependHub withDemand graph.reverse [] hub.reverse [] []
  have loadHub := paperLateMoveAll .prependHub hub.reverse markedHub rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .prependHub)) markedHub)
    (paperLateCfg (some (.mark .prependGraph)) (Function.update (Function.update markedHub 48
      (hub.reverse.reverse++paperLateHubEnd::withDemand)) 51 [])) _ at loadHub
  simp only [markedHub,paperLateSetLive,paperLateSetHub,List.reverse_reverse,List.length_reverse] at loadHub
  have markGraph := paperLateMarkRun .prependGraph withHub graph.reverse [] [] [] []
  have loadGraph := paperLateMoveAll .prependGraph graph.reverse markedGraph rfl rfl
  change PaperLateRun (paperLateCfg (some (.transfer .prependGraph)) markedGraph)
    (paperLateCfg (some (.decoded PaperLateDecoded.main)) (Function.update (Function.update markedGraph 48
      (graph.reverse.reverse++paperLateDivider::withHub)) 49 [])) _ at loadGraph
  simp only [markedGraph,paperLateSetLive,paperLateSetGraph,List.reverse_reverse,List.length_reverse] at loadGraph
  have run := paperLateThen (paperLateThen (paperLateThen (paperLateThen (paperLateThen (paperLateThen (paperLateThen
    reverse prepend) markDemand) loadDemand) markHub) loadHub) markGraph) loadGraph
  have clock : quota.length+1+(quota.length+1)+1+(demand.length+1)+1+(hub.length+1)+1+(graph.length+1) =
      2*quota.length+demand.length+hub.length+graph.length+8 := by omega
  change PaperLateRun _ _ (quota.length+1+(quota.length+1)+1+(demand.length+1)+1+(hub.length+1)+1+(graph.length+1)) at run
  rw [clock] at run
  exact run

private theorem paperLatePacked {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (draws : List (Fin n × ℕ)) (suffix : PaperLateWord) :
    encodeSteinerUnaryLateIntervalDecoded graph demand draws (steinerThinThreshold n) suffix =
      steinerUnaryOriginalLateGraph graph ++ paperLateDivider :: (encodeSteinerSeedIndexUnaryField draws ++ paperLateHubEnd ::
        (steinerUnaryOriginalLateDemand demand ++ paperLateDivider :: (steinerUnaryLateThresholdFrameAnswer n [] ++ suffix))) := by
  simp only [encodeSteinerUnaryLateIntervalDecoded,encodeSteinerUnaryLateGraphDimension,encodeSteinerUnarySeedHubRanks,
    steinerUnaryLateThresholdFrameAnswer,List.append_assoc,List.cons_append,List.nil_append]
  let frame (tail : PaperLateWord) := steinerUnaryOriginalLateGraph graph ++ paperLateDivider ::
    (encodeSteinerSeedIndexUnaryField draws ++ paperLateHubEnd :: (steinerUnaryOriginalLateDemand demand ++ paperLateDivider :: tail))
  let count := encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n)
  let ending := steinerGraphSeedWordSymbol none
  change frame ((count ++ [ending]) ++ paperLateDivider :: suffix) = frame (count ++ ending :: paperLateDivider :: suffix)
  simp only [List.append_assoc,List.singleton_append]

set_option maxHeartbeats 1000000 in
private noncomputable def paperLateRoute {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (draws : List (Fin n × ℕ)) (suffix : PaperLateWord) :
    let input := encodeSteinerUnaryLateIntervalDecoded graph demand draws (steinerThinThreshold n) suffix
    let graphArchive := (steinerUnaryOriginalLateGraph graph).reverse
    let demandArchive := (steinerUnaryOriginalLateDemand demand).reverse
    let route := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset demand).card
      (hitHub graph.toFinset (draws.map Prod.fst).toFinset demand)
    let output := steinerUnaryLateIntervalRouteReply route suffix
    let inspected := (encodeSteinerUnaryLateIntervalDecoded graph demand draws (steinerThinThreshold n) []).length
    PaperLateRun (paperLateCfg (some (.decoded PaperLateDecoded.main)) (paperLateTapes input [] [] [] [] []))
      (paperLateCfg (some .finish) (paperLateTapes output graphArchive demandArchive [] [] []))
      (steinerUnaryLateIntervalDecodedClock.eval inspected) := by
  intro input graphArchive demandArchive route output inspected
  let extra : PaperLateTapes := fun _ => []
  let body := paperLateTapes output graphArchive demandArchive [] [] []
  have child : EvalsToInTime PaperLateDecoded.step (initList PaperLateDecoded input)
      (some ⟨none,PaperLateDecoded.initialState,body⟩) (steinerUnaryLateIntervalDecodedClock.eval inspected) :=
    steinerUnaryLateIntervalDecodedMachine_run graph demand draws (steinerThinThreshold n) suffix
  have start := StackIndexEmbedding.mountedReturn_singleton paperLateDecodedSlots paperLateDecodedTag .finish extra
    (fun _ => rfl) rfl (initList PaperLateDecoded input) PaperLateDecoded.k₀ input (.decoded PaperLateDecoded.main)
    paperLateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run paperLateDecodedSlots paperLateDecodedTag .finish extra
    (base := PaperLateDecoded.m) (host := paperLateProgram) (fun _ => rfl) child
  rw [start] at run
  have inputTapes : Function.update extra 48 input = paperLateTapes input [] [] [] [] [] := by
    rw [paperLateSingle]
    exact funext (Function.update_apply extra 48 input)
  have outputTapes : StackIndexEmbedding.tapesAt paperLateDecodedSlots (fun port => (body port).map id) extra = body :=
    paperLateMountedTapes paperLateDecodedSlots body extra body (fun _ => rfl) (fun port off => False.elim (off port rfl))
  have final : StackIndexEmbedding.mountedReturn paperLateDecodedSlots paperLateDecodedTag .finish extra
      (⟨none,PaperLateDecoded.initialState,body⟩ : PaperLateDecoded.Cfg) = paperLateCfg (some .finish) body :=
    congrArg (TM2.Cfg.mk (some PaperLateLabel.finish) paperLateInitial) outputTapes
  change PaperLateRun (paperLateCfg (some (.decoded PaperLateDecoded.main)) (Function.update extra 48 input))
    (StackIndexEmbedding.mountedReturn paperLateDecodedSlots paperLateDecodedTag .finish extra
      (⟨none,PaperLateDecoded.initialState,body⟩ : PaperLateDecoded.Cfg)) _ at run
  rw [inputTapes,final] at run
  exact run

private theorem paperLateClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound calculation of the cutoff and routing in the length of the original graph, hub and request prefix. -/
noncomputable def steinerUnaryLateIntervalPaperCutoffClock : Polynomial ℕ :=
  steinerUnaryThinThresholdMachine_polytime.time + steinerUnaryLateIntervalDecodedClock.comp
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) + Polynomial.C 8 * Polynomial.X + Polynomial.C 22

set_option maxHeartbeats 1500000 in
/-- The native late decision uses the paper's thickness threshold computed from the original graph. -/
noncomputable def steinerUnaryLateIntervalPaperCutoffMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (draws : List (Fin n × ℕ)) (suffix : PaperLateWord) :
    let input := encodeSteinerUnaryLateIntervalPaperCutoff graph demand draws suffix
    let graphWord := steinerUnaryOriginalLateGraph graph
    let demandWord := steinerUnaryOriginalLateDemand demand
    let route := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset demand).card
      (hitHub graph.toFinset (draws.map Prod.fst).toFinset demand)
    let output := steinerUnaryLateIntervalRouteReply route suffix
    let size := (encodeSteinerUnaryLateIntervalPaperCutoff graph demand draws []).length
    EvalsToInTime steinerUnaryLateIntervalPaperCutoffMachine.step (initList steinerUnaryLateIntervalPaperCutoffMachine input)
      (some ⟨none,paperLateInitial,paperLateTapes output graphWord.reverse demandWord.reverse [] [] []⟩)
      (steinerUnaryLateIntervalPaperCutoffClock.eval size) := by
  intro input graphWord demandWord route output size
  let rawHub := encodeSteinerSeedIndexUnaryField draws
  let hubInput := encodeSteinerUnarySeedHubRanks draws (demandWord ++ paperLateDivider :: suffix)
  let quota := steinerUnaryLateThresholdFrameAnswer n []
  let sortSize := (encodeSteinerUnaryLateIntervalDecoded graph demand draws (steinerThinThreshold n) []).length
  let count := encodeSteinerUnaryAllVertexCandidates n
  have opened := paperLateReadGraph graph hubInput
  have staged := paperLateStageCount n hubInput graphWord.reverse
  have arithmetic := paperLateComputeThreshold n hubInput graphWord.reverse
  have drain := paperLateDrain count hubInput graphWord.reverse quota
  rw [show count.length=n from paperLateCountLength n] at drain
  have pieces := paperLateReadRequest rawHub demandWord graphWord.reverse quota suffix (paperLateHubSafe draws) (paperLateDemandSafe demand)
  have packed := paperLateAssemble graphWord rawHub demandWord quota suffix
  rw [← paperLatePacked graph demand draws suffix] at packed
  have routed := paperLateRoute graph demand draws suffix
  have halt : PaperLateRun (paperLateCfg (some .finish) (paperLateTapes output graphWord.reverse demandWord.reverse [] [] []))
      (paperLateCfg none (paperLateTapes output graphWord.reverse demandWord.reverse [] [] [])) 1 := paperLateOne rfl
  have run := paperLateThen (paperLateThen (paperLateThen (paperLateThen (paperLateThen (paperLateThen
    (paperLateThen opened staged) arithmetic) drain) pieces) packed) routed) halt
  change PaperLateRun (paperLateCfg (some (.dimension PaperLateDimension.main)) (paperLateTapes input [] [] [] [] []))
    (paperLateCfg none (paperLateTapes output graphWord.reverse demandWord.reverse [] [] []))
    (graphWord.length+1+(n+2)+(steinerUnaryThinThresholdMachine_polytime.time.eval n+2*n+3)+(n+1)+
      (rawHub.length+demandWord.length+2)+(2*quota.length+demandWord.length+rawHub.length+graphWord.length+8)+
      steinerUnaryLateIntervalDecodedClock.eval sortSize+1) at run
  have enter : paperLateCfg (some (.dimension PaperLateDimension.main)) (paperLateTapes input [] [] [] [] []) = initList PaperLateHost input :=
    congrArg (TM2.Cfg.mk (some (PaperLateLabel.dimension PaperLateDimension.main)) paperLateInitial) (paperLateSingle input)
  rw [enter] at run
  have rawSize : size = graphWord.length+rawHub.length+demandWord.length+3 := by
    simp only [size,encodeSteinerUnaryLateIntervalPaperCutoff,encodeSteinerUnaryLateGraphDimension,encodeSteinerUnarySeedHubRanks,
      graphWord,rawHub,demandWord,List.length_append,List.length_cons,List.length_nil]
    omega
  have packedSize : sortSize = size+quota.length := by
    simp only [sortSize,paperLatePacked,graphWord,rawHub,demandWord,quota,rawSize,List.length_append,List.length_cons,List.length_nil]
    omega
  have graphSize : n ≤ graphWord.length := by
    simp only [graphWord,steinerUnaryOriginalLateGraph_dimension_and_rows,paperLateCountLength,List.length_append,List.length_cons]
    omega
  have cutoffSize : quota.length ≤ n+2 := steinerUnaryLateThresholdFrameAnswer_length_le n
  have nativeCutoff : steinerUnaryThinThresholdMachine_polytime.time.eval n ≤ steinerUnaryThinThresholdMachine_polytime.time.eval size :=
    paperLateClockMono _ (show n≤size by omega)
  have nativeRouting : steinerUnaryLateIntervalDecodedClock.eval sortSize ≤ steinerUnaryLateIntervalDecodedClock.eval (2*size+2) :=
    paperLateClockMono _ (show sortSize≤2*size+2 by omega)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateIntervalPaperCutoffClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
