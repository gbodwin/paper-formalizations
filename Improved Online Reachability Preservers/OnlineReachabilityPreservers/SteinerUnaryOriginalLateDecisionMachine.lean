import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryLateIntervalPaperCutoffMachine
import OnlineReachabilityPreservers.SteinerUnaryLateSeedStatusMachine
import OnlineReachabilityPreservers.SteinerNativeSeedIndexOrders

/-! Decide one late request using the original graph and finite tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawLateSymbol := SteinerGraphSeedStartSymbol
private abbrev RawLateWord := List RawLateSymbol
private abbrev RawLateTapes := Fin 57 → RawLateWord
private abbrev RawLateSeed (h : ℕ) := steinerUnaryOriginalLateSeedStatusMachine h
private abbrev RawLateRoute := steinerUnaryLateIntervalPaperCutoffMachine
private def rawLateSeparator : RawLateSymbol := steinerGraphSeedEarlyDivider
private def rawLateHubEnd : RawLateSymbol := steinerSeedIndexFieldEnd false

/-- The original graph and finite tape are followed by the revealed request. -/
def encodeSteinerUnaryOriginalLateDecision {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (suffix : RawLateWord) : RawLateWord :=
  encodeSteinerUnaryGraphSeedStart graph tape ++ rawLateSeparator ::
    (steinerUnaryOriginalLateDemand demand ++ rawLateSeparator :: suffix)

private def rawLateBits (bits : List Bool) : RawLateWord :=
  bits.map fun bit => steinerGraphSeedWordSymbol (some bit)

private theorem rawLateSourceFrame {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerUnaryGraphSeedStart graph tape = steinerUnaryOriginalLateGraph graph ++ rawLateSeparator :: rawLateBits tape := by
  simp only [encodeSteinerUnaryGraphSeedStart, encodeSteinerUnaryGraphSeedDecoder, steinerUnaryOriginalLateGraph,
    List.map_append, List.map_cons, List.map_map, rawLateSeparator, rawLateBits]
  rfl

private def rawLateDraws {n : ℕ} (rows : List (Fin (Fintype.card (Fin n)) × ℕ)) : List (Fin n × ℕ) :=
  rows.map fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2)

private theorem rawLateDrawsWord {n : ℕ} (rows : List (Fin (Fintype.card (Fin n)) × ℕ)) :
    encodeSteinerSeedIndexUnaryField (rawLateDraws rows) = encodeSteinerSeedIndexUnaryField rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [rawLateDraws, List.map_cons, encodeSteinerSeedIndexUnaryField, List.flatMap_cons]
    rw [steinerVertexIndex_fin_symm_val]
    exact congrArg _ ih

/-- With a complete decode, the late decision uses the actual accepted
hubs and the original graph. The two finite-tape failures have no route. -/
noncomputable def steinerUnaryOriginalLateDecisionAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) : Option (SteinerLateIntervalRoute n) :=
  let budget := steinerBitBudget graph.toFinset h
  if tape.length < budget then none
  else (steinerGraphSeedFieldsOfTape h graph (tape.take budget)).map fun fields =>
    let hubs := (rawLateDraws fields.2.1).map Prod.fst |>.toFinset
    steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset demand).card
      (hitHub graph.toFinset hubs demand)

private instance : DecidableEq RawLateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RawLateSymbol := RawLateRoute.Γk₀Fin
private instance : Fintype (RawLateSeed 0).Λ := (RawLateSeed 0).ΛFin
private instance : Fintype (RawLateSeed 0).σ := (RawLateSeed 0).σFin
private instance : Fintype RawLateRoute.Λ := RawLateRoute.ΛFin
private instance : Fintype RawLateRoute.σ := RawLateRoute.σFin

private inductive RawLateTransfer where
  | graph | bits | demand | seedBits | hub | routeDemand | routeHub | routeGraph
  deriving DecidableEq

private instance : Fintype RawLateTransfer where
  elems := {.graph,.bits,.demand,.seedBits,.hub,.routeDemand,.routeHub,.routeGraph}
  complete transfer := by cases transfer <;> decide

private inductive RawLateLabel where
  | transfer (phase : RawLateTransfer)
  | seedDivider
  | copyGraph | restoreGraph
  | seed (label : (RawLateSeed 0).Λ)
  | inspect
  | copyHub | restoreHub
  | restoreHubEnd | restoreStatus
  | demandDivider | hubDivider | graphDivider
  | route (label : RawLateRoute.Λ)
  | finish
  deriving Fintype

private abbrev RawLateRegister := Option RawLateSymbol × (RawLateSeed 0).σ × RawLateRoute.σ
private abbrev RawLateCode := StackMachineTag.Program (Fin 57) RawLateSymbol RawLateLabel RawLateRegister
private def rawLateInitial : RawLateRegister := (none,(RawLateSeed 0).initialState,RawLateRoute.initialState)
private def rawLateRecord (seen : Option RawLateSymbol) : RawLateRegister := (seen,rawLateInitial.2)
private def rawLateNext (label : RawLateLabel) : RawLateCode := load (fun _ => rawLateInitial) (goto fun _ => label)

private def rawLateSeedSlots : Fin 31 ↪ Fin 57 where
  toFun i := if i = 0 then 54 else if i = 1 then 55 else ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := by
    intro x y same
    change (if x = 0 then (54 : Fin 57) else if x = 1 then 55 else ⟨x.val,_⟩) =
      (if y = 0 then 54 else if y = 1 then 55 else ⟨y.val,_⟩) at same
    split at same <;> split at same <;> try split at same <;> try split at same
    all_goals
      have equal := congrArg (Fin.val : Fin 57 → ℕ) same
      try norm_num at equal
    all_goals first | exact Fin.ext equal | omega

private def rawLateRouteSlots : Fin 54 ↪ Fin 57 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 57 → ℕ) equal)

private def rawLateSeedTag : StackMachineTag RawLateSymbol RawLateSymbol (RawLateSeed 0).Λ RawLateLabel
    (RawLateSeed 0).σ RawLateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,RawLateRoute.initialState)
  readRegister := Prod.fst ∘ Prod.snd
  writeLabel := .seed
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawLateRouteTag : StackMachineTag RawLateSymbol RawLateSymbol RawLateRoute.Λ RawLateLabel
    RawLateRoute.σ RawLateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,(RawLateSeed 0).initialState,state)
  readRegister := Prod.snd ∘ Prod.snd
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawLateMove (phase : RawLateTransfer) (source destination : Fin 57) (apart : source ≠ destination)
    (delimiter : Option RawLateSymbol) (next : RawLateLabel) :
    StackPrefixMove (Fin 57) RawLateSymbol RawLateLabel RawLateRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .transfer phase
  after := some next
  initial := rawLateInitial
  record := rawLateRecord
  read := Prod.fst
  read_record _ := rfl

private def rawLatePart : RawLateTransfer → StackPrefixMove (Fin 57) RawLateSymbol RawLateLabel RawLateRegister
  | .graph => rawLateMove .graph 56 49 (by decide) (some rawLateSeparator) (.transfer .bits)
  | .bits => rawLateMove .bits 56 51 (by decide) (some rawLateSeparator) (.transfer .demand)
  | .demand => rawLateMove .demand 56 50 (by decide) (some rawLateSeparator) (.transfer .seedBits)
  | .seedBits => rawLateMove .seedBits 51 5 (by decide) none .seedDivider
  | .hub => rawLateMove .hub 54 51 (by decide) (some rawLateHubEnd) .restoreHubEnd
  | .routeDemand => rawLateMove .routeDemand 50 48 (by decide) none .hubDivider
  | .routeHub => rawLateMove .routeHub 51 48 (by decide) none .graphDivider
  | .routeGraph => rawLateMove .routeGraph 49 48 (by decide) none (.route RawLateRoute.main)

private def rawLateCopy (source destination : Fin 57) (sourceScratch : source ≠ 52) (apart : source ≠ destination)
    (destinationScratch : destination ≠ 52) (scan restore next : RawLateLabel) :
    StackWordCopy (Fin 57) RawLateSymbol RawLateLabel RawLateRegister where
  source := source
  scratch := 52
  destination := destination
  source_scratch := sourceScratch
  source_destination := apart
  scratch_destination := destinationScratch.symm
  scan := scan
  restore := restore
  after := some next
  initial := rawLateInitial
  record := rawLateRecord
  read := Prod.fst
  read_record _ := rfl

private def rawLateCopyGraph : StackWordCopy (Fin 57) RawLateSymbol RawLateLabel RawLateRegister :=
  rawLateCopy 49 5 (by decide) (by decide) (by decide) .copyGraph .restoreGraph (.seed (RawLateSeed 0).main)

private def rawLateCopyHub : StackWordCopy (Fin 57) RawLateSymbol RawLateLabel RawLateRegister :=
  rawLateCopy 51 54 (by decide) (by decide) (by decide) .copyHub .restoreHub .restoreStatus

private def rawLateMark (slot : Fin 57) (symbol : RawLateSymbol) (next : RawLateLabel) : RawLateCode :=
  push slot (fun _ => symbol) (rawLateNext next)

private def rawLateProgram (h : ℕ) : RawLateLabel → RawLateCode
  | .transfer phase => (rawLatePart phase).code
  | .seedDivider => rawLateMark 5 rawLateSeparator .copyGraph
  | .copyGraph => rawLateCopyGraph.scanCode
  | .restoreGraph => rawLateCopyGraph.restorePart.code
  | .seed label => StackIndexEmbedding.statement rawLateSeedSlots
      (rawLateSeedTag.returningStatement .inspect ((RawLateSeed h).m label))
  | .inspect => peek 54 (fun _ => rawLateRecord) <|
      branch (fun state => decide (state.1 = some (steinerLateSeedStatusTag .ready)))
        (pop 54 (fun _ _ => rawLateInitial) (rawLateNext (.transfer .hub)))
        (load (fun _ => rawLateInitial) halt)
  | .restoreHubEnd => rawLateMark 54 rawLateHubEnd .copyHub
  | .copyHub => rawLateCopyHub.scanCode
  | .restoreHub => rawLateCopyHub.restorePart.code
  | .restoreStatus => rawLateMark 54 (steinerLateSeedStatusTag .ready) .demandDivider
  | .demandDivider => rawLateMark 48 rawLateSeparator (.transfer .routeDemand)
  | .hubDivider => rawLateMark 48 rawLateHubEnd (.transfer .routeHub)
  | .graphDivider => rawLateMark 48 rawLateSeparator (.transfer .routeGraph)
  | .route label => StackIndexEmbedding.statement rawLateRouteSlots
      (rawLateRouteTag.returningStatement .finish (RawLateRoute.m label))
  | .finish => load (fun _ => rawLateInitial) halt

/-- Read the original graph, finite tape and one request, then call the
native random seed reader and cutoff router on their exact inputs. -/
abbrev steinerUnaryOriginalLateDecisionMachine (h : ℕ) : FinTM2 where
  K := Fin 57
  k₀ := 56
  k₁ := 48
  Γ _ := RawLateSymbol
  Λ := RawLateLabel
  main := .transfer .graph
  σ := RawLateRegister
  initialState := rawLateInitial
  m := rawLateProgram h

private abbrev RawLateHost := steinerUnaryOriginalLateDecisionMachine
private def rawLateTapes (route graph demand buffer scratch seed result early suffix : RawLateWord) : RawLateTapes :=
  fun slot => if slot = 48 then route else if slot = 49 then graph else if slot = 50 then demand
    else if slot = 51 then buffer else if slot = 52 then scratch else if slot = 5 then seed
    else if slot = 54 then result else if slot = 55 then early else if slot = 56 then suffix else []

private def rawLateCfg (h : ℕ) (label : Option RawLateLabel) (tapes : RawLateTapes) : (RawLateHost h).Cfg :=
  ⟨label,rawLateInitial,tapes⟩

private abbrev RawLateRun {h : ℕ} (first last : (RawLateHost h).Cfg) (ticks : ℕ) :=
  EvalsToInTime (RawLateHost h).step first (some last) ticks

/-- The late decision, reversed original graph and request, exact seed
status and payload, reversed early field, and opaque following input. -/
def steinerUnaryOriginalLateDecisionHalted (h : ℕ) (route graph demand result early suffix : RawLateWord) :
    (steinerUnaryOriginalLateDecisionMachine h).Cfg :=
  rawLateCfg h none (rawLateTapes route graph demand [] [] [] result early suffix)

private def rawLateOne {h : ℕ} {first last : (RawLateHost h).Cfg}
    (step : (RawLateHost h).step first = some last) : RawLateRun (h := h) first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def rawLateThen {h : ℕ} {first middle last : (RawLateHost h).Cfg} {x y : ℕ}
    (before : RawLateRun (h := h) first middle x) (after : RawLateRun (h := h) middle last y) :
    RawLateRun (h := h) first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem rawLateSet48 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 48 word =
      rawLateTapes word graph demand buffer scratch seed result early suffix := by
  funext slot
  by_cases same : slot = 48 <;> simp [rawLateTapes, same]

private theorem rawLateSet49 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 49 word =
      rawLateTapes route word demand buffer scratch seed result early suffix := by
  funext slot
  by_cases same : slot = 49 <;> simp [rawLateTapes,same]

private theorem rawLateSet50 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 50 word =
      rawLateTapes route graph word buffer scratch seed result early suffix := by
  funext slot
  by_cases same : slot = 50 <;> simp [rawLateTapes,same]

private theorem rawLateSet51 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 51 word =
      rawLateTapes route graph demand word scratch seed result early suffix := by
  funext slot
  by_cases same : slot = 51 <;> simp [rawLateTapes,same]

private theorem rawLateSet5 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 5 word =
      rawLateTapes route graph demand buffer scratch word result early suffix := by
  funext slot
  by_cases same : slot = 5 <;> simp [rawLateTapes,same]

private theorem rawLateSet54 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 54 word =
      rawLateTapes route graph demand buffer scratch seed word early suffix := by
  funext slot
  by_cases same : slot = 54 <;> simp [rawLateTapes,same]

private theorem rawLateSet56 (route graph demand buffer scratch seed result early suffix word : RawLateWord) :
    Function.update (rawLateTapes route graph demand buffer scratch seed result early suffix) 56 word =
      rawLateTapes route graph demand buffer scratch seed result early word := by
  funext slot
  by_cases same : slot = 56 <;> simp [rawLateTapes,same]

private theorem rawLatePartAgain (phase : RawLateTransfer) : (rawLatePart phase).again = .transfer phase := by
  cases phase <;> rfl
private theorem rawLatePartInitial (phase : RawLateTransfer) : (rawLatePart phase).initial = rawLateInitial := by
  cases phase <;> rfl
private theorem rawLatePartInsert (phase : RawLateTransfer) : (rawLatePart phase).insert = [] := by
  cases phase <;> rfl

private def rawLateCut (h : ℕ) (phase : RawLateTransfer) (word rest : RawLateWord) (tapes : RawLateTapes)
    (separator : RawLateSymbol) (delimiter : (rawLatePart phase).delimiter = some separator)
    (input : tapes (rawLatePart phase).source = word ++ separator :: rest) (safe : separator ∉ word) :
    RawLateRun (h := h) (rawLateCfg h (some (.transfer phase)) tapes)
      (rawLateCfg h (rawLatePart phase).after
        (Function.update (Function.update tapes (rawLatePart phase).destination
          (word.reverse ++ tapes (rawLatePart phase).destination)) (rawLatePart phase).source rest)) (word.length+1) := by
  have on : rawLateProgram h (rawLatePart phase).again = (rawLatePart phase).code := by rw [rawLatePartAgain]; rfl
  have allow (symbol : RawLateSymbol) (inside : symbol ∈ word) : (rawLatePart phase).accept (some symbol) = true := by
    have distinct : symbol ≠ separator := fun equal => safe (equal ▸ inside)
    simp [StackPrefixMove.accept, delimiter,distinct]
  have stop : (rawLatePart phase).accept (separator :: rest).head? = false := by
    simp [StackPrefixMove.accept,delimiter]
  have run := (rawLatePart phase).run on word (separator :: rest) tapes input allow stop
  simp only [StackPrefixMove.afterTapes,rawLatePartAgain,rawLatePartInitial,rawLatePartInsert,List.nil_append,List.tail_cons] at run
  exact run

private def rawLateMoveAll (h : ℕ) (phase : RawLateTransfer) (word : RawLateWord) (tapes : RawLateTapes)
    (delimiter : (rawLatePart phase).delimiter = none) (input : tapes (rawLatePart phase).source = word) :
    RawLateRun (h := h) (rawLateCfg h (some (.transfer phase)) tapes)
      (rawLateCfg h (rawLatePart phase).after
        (Function.update (Function.update tapes (rawLatePart phase).destination
          (word.reverse ++ tapes (rawLatePart phase).destination)) (rawLatePart phase).source [])) (word.length+1) := by
  have on : rawLateProgram h (rawLatePart phase).again = (rawLatePart phase).code := by rw [rawLatePartAgain]; rfl
  have run := (rawLatePart phase).runAll on word tapes input delimiter
  simp only [StackPrefixMove.afterTapes,rawLatePartAgain,rawLatePartInitial,rawLatePartInsert,List.nil_append,List.tail_nil] at run
  exact run

private def rawLateMarkRun (h : ℕ) (before after : RawLateLabel) (port : Fin 57) (mark : RawLateSymbol) (tapes : RawLateTapes)
    (instruction : rawLateProgram h before = rawLateMark port mark after) :
    RawLateRun (h := h) (rawLateCfg h (some before) tapes)
      (rawLateCfg h (some after) (Function.update tapes port (mark :: tapes port))) 1 := by
  apply rawLateOne
  change some (TM2.stepAux (rawLateProgram h before) rawLateInitial tapes) = _
  rw [instruction]
  rfl

private def rawLateReadFrames (h : ℕ) (graph bits demand suffix : RawLateWord)
    (graphSafe : rawLateSeparator ∉ graph) (bitsSafe : rawLateSeparator ∉ bits) (demandSafe : rawLateSeparator ∉ demand) :
    RawLateRun (h := h) (rawLateCfg h (some (.transfer .graph)) (rawLateTapes [] [] [] [] [] [] [] []
      (graph ++ rawLateSeparator :: (bits ++ rawLateSeparator :: (demand ++ rawLateSeparator :: suffix)))))
      (rawLateCfg h (some .seedDivider) (rawLateTapes [] graph.reverse demand.reverse [] [] bits [] [] suffix))
      (graph.length+2*bits.length+demand.length+4) := by
  let following := demand ++ rawLateSeparator :: suffix
  let inputBits := bits ++ rawLateSeparator :: following
  have opened := rawLateCut h .graph graph inputBits (rawLateTapes [] [] [] [] [] [] [] []
    (graph ++ rawLateSeparator :: inputBits)) rawLateSeparator rfl rfl graphSafe
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .bits))
    (Function.update (Function.update _ 49 (graph.reverse ++ [])) 56 inputBits)) _ at opened
  rw [List.append_nil,rawLateSet49,rawLateSet56] at opened
  have readBits := rawLateCut h .bits bits following (rawLateTapes [] graph.reverse [] [] [] [] [] [] inputBits)
    rawLateSeparator rfl rfl bitsSafe
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .demand))
    (Function.update (Function.update _ 51 (bits.reverse ++ [])) 56 following)) _ at readBits
  rw [List.append_nil,rawLateSet51,rawLateSet56] at readBits
  have readDemand := rawLateCut h .demand demand suffix
    (rawLateTapes [] graph.reverse [] bits.reverse [] [] [] [] following) rawLateSeparator rfl rfl demandSafe
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .seedBits))
    (Function.update (Function.update _ 50 (demand.reverse ++ [])) 56 suffix)) _ at readDemand
  rw [List.append_nil,rawLateSet50,rawLateSet56] at readDemand
  have restored := rawLateMoveAll h .seedBits bits.reverse
    (rawLateTapes [] graph.reverse demand.reverse bits.reverse [] [] [] [] suffix) rfl rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .seedDivider)
    (Function.update (Function.update _ 5 (bits.reverse.reverse ++ [])) 51 [])) _ at restored
  rw [List.reverse_reverse,List.append_nil,rawLateSet5,rawLateSet51,List.length_reverse] at restored
  have run := rawLateThen (rawLateThen (rawLateThen opened readBits) readDemand) restored
  convert run using 1
  omega

private def rawLatePackSeed (h : ℕ) (graph bits demand suffix : RawLateWord) :
    RawLateRun (h := h) (rawLateCfg h (some .seedDivider)
      (rawLateTapes [] graph.reverse demand.reverse [] [] bits [] [] suffix))
      (rawLateCfg h (some (.seed (RawLateSeed 0).main))
        (rawLateTapes [] graph.reverse demand.reverse [] [] (graph ++ rawLateSeparator :: bits) [] [] suffix))
      (2*graph.length+3) := by
  have mark := rawLateMarkRun h .seedDivider .copyGraph 5 rawLateSeparator
    (rawLateTapes [] graph.reverse demand.reverse [] [] bits [] [] suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .copyGraph)
    (Function.update _ 5 (rawLateSeparator :: bits))) _ at mark
  rw [rawLateSet5] at mark
  have copied := rawLateCopyGraph.run (host := rawLateProgram h) rfl rfl graph.reverse
    (rawLateTapes [] graph.reverse demand.reverse [] [] (rawLateSeparator :: bits) [] [] suffix) rfl rfl
  change RawLateRun (h := h) (rawLateCfg h (some .copyGraph) _) (rawLateCfg h (some (.seed (RawLateSeed 0).main))
    (Function.update _ 5 (graph.reverse.reverse ++ rawLateSeparator :: bits))) (2*graph.reverse.length+2) at copied
  rw [List.reverse_reverse,rawLateSet5,List.length_reverse] at copied
  have run := rawLateThen mark copied
  convert run using 1
  omega

private theorem rawLateSeedMountedTapes (graph demand suffix seed result early : RawLateWord)
    (native : Fin 31 → RawLateWord)
    (shape : ∀ i, native i = if i = 5 then seed else if i = 0 then result else if i = 1 then early else []) :
    StackIndexEmbedding.tapesAt rawLateSeedSlots (fun i => (native i).map id)
        (rawLateTapes [] graph demand [] [] [] [] [] suffix) =
      rawLateTapes [] graph demand [] [] seed result early suffix := by
  funext slot
  by_cases mounted : ∃ i, rawLateSeedSlots i = slot
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, rawLateSeedSlots i ≠ slot := fun i eq => mounted ⟨i,eq⟩
    have notSeed : slot ≠ 5 := (outside 5).symm
    have notStatus : slot ≠ 54 := (outside 0).symm
    have notEarly : slot ≠ 55 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [rawLateTapes,notSeed,notStatus,notEarly,ite_false]

private noncomputable def rawLateReadSeed (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (demand suffix : RawLateWord) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let savedGraph := (steinerUnaryOriginalLateGraph graph).reverse
    let answer := steinerUnaryLateSeedStatusAnswer h graph tape
    RawLateRun (h := h) (rawLateCfg h (some (.seed (RawLateSeed 0).main))
      (rawLateTapes [] savedGraph demand [] [] input [] [] suffix))
      (rawLateCfg h (some .inspect) (rawLateTapes [] savedGraph demand [] [] []
        (steinerLateSeedStatusTag answer.1 :: answer.2.1) answer.2.2 suffix))
      ((steinerUnaryOriginalLateSeedStatusClock h).eval input.length) := by
  intro input savedGraph answer
  let extra := rawLateTapes [] savedGraph demand [] [] [] [] [] suffix
  let ready := steinerLateSeedStatusTag answer.1 :: answer.2.1
  let arch := answer.2.2
  let baseStart := initList (RawLateSeed h) input
  let baseStop := steinerUnaryOriginalLateSeedStatusHalted h answer.1 answer.2.1 arch
  let native := steinerUnaryOriginalLateSeedStatusMachine_run h graph tape
  let time := (steinerUnaryOriginalLateSeedStatusClock h).eval input.length
  have lifted := StackIndexEmbedding.mountedReturn_run rawLateSeedSlots rawLateSeedTag .inspect extra
    (base := (RawLateSeed h).m) (host := rawLateProgram h) (fun _ => rfl) native
  have enter : StackIndexEmbedding.mountedReturn rawLateSeedSlots rawLateSeedTag .inspect extra baseStart =
      rawLateCfg h (some (.seed (RawLateSeed 0).main)) (rawLateTapes [] savedGraph demand [] [] input [] [] suffix) := by
    apply congrArg (fun tapes : RawLateTapes => (⟨some (.seed (RawLateSeed 0).main),rawLateInitial,tapes⟩ : (RawLateHost h).Cfg))
    apply rawLateSeedMountedTapes
    intro i
    change (if i = 5 then input else []) = if i = 5 then input else if i = 0 then [] else if i = 1 then [] else []
    simp
  have finish : StackIndexEmbedding.mountedReturn rawLateSeedSlots rawLateSeedTag .inspect extra baseStop =
      rawLateCfg h (some .inspect) (rawLateTapes [] savedGraph demand [] [] [] ready arch suffix) := by
    apply congrArg (fun tapes : RawLateTapes => (⟨some .inspect,rawLateInitial,tapes⟩ : (RawLateHost h).Cfg))
    apply rawLateSeedMountedTapes
    intro i
    change (if i = 0 then ready else if i = 1 then arch else []) =
      if i = 5 then [] else if i = 0 then ready else if i = 1 then arch else []
    by_cases inputPort : i = 5
    · subst i; rfl
    · simp only [inputPort,ite_false]
  change EvalsToInTime (RawLateHost h).step
    (StackIndexEmbedding.mountedReturn rawLateSeedSlots rawLateSeedTag .inspect extra baseStart)
    (some (StackIndexEmbedding.mountedReturn rawLateSeedSlots rawLateSeedTag .inspect extra baseStop)) time at lifted
  rw [enter,finish] at lifted
  exact lifted

private def rawLateNoRoute (h : ℕ) (graph demand statusPayload early suffix : RawLateWord)
    (status : SteinerLateSeedStatus) (failed : status ≠ .ready) :
    RawLateRun (h := h) (rawLateCfg h (some .inspect) (rawLateTapes [] graph demand [] [] []
      (steinerLateSeedStatusTag status :: statusPayload) early suffix))
      (steinerUnaryOriginalLateDecisionHalted h [] graph demand
        (steinerLateSeedStatusTag status :: statusPayload) early suffix) 1 := by
  cases status with
  | sampleShort => exact rawLateOne rfl
  | decoderShort => exact rawLateOne rfl
  | ready => exact (failed rfl).elim

private def rawLateInspectReady (h : ℕ) (graph demand payload early suffix : RawLateWord) :
    RawLateRun (h := h) (rawLateCfg h (some .inspect) (rawLateTapes [] graph demand [] [] []
      (steinerLateSeedStatusTag .ready :: payload) early suffix))
      (rawLateCfg h (some (.transfer .hub)) (rawLateTapes [] graph demand [] [] [] payload early suffix)) 1 := by
  apply rawLateOne
  change some (⟨some (.transfer .hub),rawLateInitial,Function.update
    (rawLateTapes [] graph demand [] [] [] (steinerLateSeedStatusTag .ready :: payload) early suffix) 54 payload⟩ :
      (RawLateHost h).Cfg) = _
  rw [rawLateSet54]
  rfl

private def rawLateReadHub (h : ℕ) (graph demand hub following early suffix : RawLateWord)
    (hubSafe : rawLateHubEnd ∉ hub) :
    let payload := hub ++ rawLateHubEnd :: following
    let result := steinerLateSeedStatusTag .ready :: payload
    RawLateRun (h := h) (rawLateCfg h (some .inspect) (rawLateTapes [] graph demand [] [] [] result early suffix))
      (rawLateCfg h (some .demandDivider) (rawLateTapes [] graph demand hub.reverse [] [] result early suffix))
      (3*hub.length+6) := by
  intro payload result
  have inspect := rawLateInspectReady h graph demand payload early suffix
  have takesHub := rawLateCut h .hub hub following (rawLateTapes [] graph demand [] [] [] payload early suffix)
    rawLateHubEnd rfl rfl hubSafe
  change RawLateRun (h := h) _ (rawLateCfg h (some .restoreHubEnd)
    (Function.update (Function.update _ 51 (hub.reverse ++ [])) 54 following)) _ at takesHub
  rw [List.append_nil,rawLateSet51,rawLateSet54] at takesHub
  have endMark := rawLateMarkRun h .restoreHubEnd .copyHub 54 rawLateHubEnd
    (rawLateTapes [] graph demand hub.reverse [] [] following early suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .copyHub) (Function.update _ 54 (rawLateHubEnd :: following))) _ at endMark
  rw [rawLateSet54] at endMark
  have copied := rawLateCopyHub.run (host := rawLateProgram h) rfl rfl hub.reverse
    (rawLateTapes [] graph demand hub.reverse [] [] (rawLateHubEnd :: following) early suffix) rfl rfl
  change RawLateRun (h := h) (rawLateCfg h (some .copyHub) _)
    (rawLateCfg h (some .restoreStatus) (Function.update _ 54 (hub.reverse.reverse ++ rawLateHubEnd :: following)))
    (2*hub.reverse.length+2) at copied
  rw [List.reverse_reverse,rawLateSet54,List.length_reverse] at copied
  have status := rawLateMarkRun h .restoreStatus .demandDivider 54 (steinerLateSeedStatusTag .ready)
    (rawLateTapes [] graph demand hub.reverse [] [] payload early suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .demandDivider) (Function.update _ 54 result)) _ at status
  rw [rawLateSet54] at status
  have run := rawLateThen (rawLateThen (rawLateThen (rawLateThen inspect takesHub) endMark) copied) status
  convert run using 1
  omega

private def rawLatePackRoute (h : ℕ) (graph demand hub result early suffix : RawLateWord) :
    let request := demand ++ [rawLateSeparator]
    let sampled := hub ++ rawLateHubEnd :: request
    let packed := graph ++ rawLateSeparator :: sampled
    RawLateRun (h := h) (rawLateCfg h (some .demandDivider)
      (rawLateTapes [] graph.reverse demand.reverse hub.reverse [] [] result early suffix))
      (rawLateCfg h (some (.route RawLateRoute.main))
        (rawLateTapes packed [] [] [] [] [] result early suffix))
      (graph.length+demand.length+hub.length+6) := by
  intro request sampled packed
  have first := rawLateMarkRun h .demandDivider (.transfer .routeDemand) 48 rawLateSeparator
    (rawLateTapes [] graph.reverse demand.reverse hub.reverse [] [] result early suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .routeDemand))
    (Function.update _ 48 [rawLateSeparator])) _ at first
  rw [rawLateSet48] at first
  have restoredDemand := rawLateMoveAll h .routeDemand demand.reverse
    (rawLateTapes [rawLateSeparator] graph.reverse demand.reverse hub.reverse [] [] result early suffix) rfl rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .hubDivider)
    (Function.update (Function.update _ 48 (demand.reverse.reverse ++ [rawLateSeparator])) 50 [])) _ at restoredDemand
  rw [List.reverse_reverse,rawLateSet48,rawLateSet50,List.length_reverse] at restoredDemand
  have second := rawLateMarkRun h .hubDivider (.transfer .routeHub) 48 rawLateHubEnd
    (rawLateTapes request graph.reverse [] hub.reverse [] [] result early suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .routeHub))
    (Function.update _ 48 (rawLateHubEnd :: request))) _ at second
  rw [rawLateSet48] at second
  have restoredHub := rawLateMoveAll h .routeHub hub.reverse
    (rawLateTapes (rawLateHubEnd :: request) graph.reverse [] hub.reverse [] [] result early suffix) rfl rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some .graphDivider)
    (Function.update (Function.update _ 48 (hub.reverse.reverse ++ rawLateHubEnd :: request)) 51 [])) _ at restoredHub
  rw [List.reverse_reverse,rawLateSet48,rawLateSet51,List.length_reverse] at restoredHub
  have third := rawLateMarkRun h .graphDivider (.transfer .routeGraph) 48 rawLateSeparator
    (rawLateTapes sampled graph.reverse [] [] [] [] result early suffix) rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some (.transfer .routeGraph))
    (Function.update _ 48 (rawLateSeparator :: sampled))) _ at third
  rw [rawLateSet48] at third
  have restoredGraph := rawLateMoveAll h .routeGraph graph.reverse
    (rawLateTapes (rawLateSeparator :: sampled) graph.reverse [] [] [] [] result early suffix) rfl rfl
  change RawLateRun (h := h) _ (rawLateCfg h (some (.route RawLateRoute.main))
    (Function.update (Function.update _ 48 (graph.reverse.reverse ++ rawLateSeparator :: sampled)) 49 [])) _ at restoredGraph
  rw [List.reverse_reverse,rawLateSet48,rawLateSet49,List.length_reverse] at restoredGraph
  have run := rawLateThen (rawLateThen (rawLateThen (rawLateThen (rawLateThen first restoredDemand) second)
    restoredHub) third) restoredGraph
  convert run using 1
  omega

private theorem rawLateRouteMountedTapes (route graph demand result early suffix : RawLateWord)
    (active : Fin 54 → RawLateWord)
    (shape : ∀ i, active i = if i = 48 then route else if i = 49 then graph else if i = 50 then demand else []) :
    StackIndexEmbedding.tapesAt rawLateRouteSlots (fun i => (active i).map id)
        (rawLateTapes [] [] [] [] [] [] result early suffix) =
      rawLateTapes route graph demand [] [] [] result early suffix := by
  funext slot
  by_cases mounted : ∃ i, rawLateRouteSlots i = slot
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, rawLateRouteSlots i ≠ slot := fun i eq => mounted ⟨i,eq⟩
    have notRoute : slot ≠ 48 := (outside 48).symm
    have notGraph : slot ≠ 49 := (outside 49).symm
    have notDemand : slot ≠ 50 := (outside 50).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [rawLateTapes,notRoute,notGraph,notDemand,ite_false]

private noncomputable def rawLateClassify (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (draws : List (Fin n × ℕ)) (result early suffix : RawLateWord) :
    let input := encodeSteinerUnaryLateIntervalPaperCutoff graph demand draws []
    let graphWord := steinerUnaryOriginalLateGraph graph
    let demandWord := steinerUnaryOriginalLateDemand demand
    let decision := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset demand).card
      (hitHub graph.toFinset (draws.map Prod.fst).toFinset demand)
    let reply := steinerUnaryLateIntervalRouteReply decision []
    RawLateRun (h := h) (rawLateCfg h (some (.route RawLateRoute.main))
      (rawLateTapes input [] [] [] [] [] result early suffix))
      (steinerUnaryOriginalLateDecisionHalted h reply graphWord.reverse demandWord.reverse result early suffix)
      (steinerUnaryLateIntervalPaperCutoffClock.eval input.length+1) := by
  intro input graphWord demandWord decision reply
  let extra := rawLateTapes [] [] [] [] [] [] result early suffix
  let baseStart := initList RawLateRoute input
  let baseStop : RawLateRoute.Cfg :=
    ⟨none,RawLateRoute.initialState,fun i => if i = 48 then reply else if i = 49 then graphWord.reverse
      else if i = 50 then demandWord.reverse else if i = 51 then [] else if i = 52 then [] else if i = 53 then [] else []⟩
  let time := steinerUnaryLateIntervalPaperCutoffClock.eval input.length
  have native : EvalsToInTime RawLateRoute.step baseStart (some baseStop) time :=
    steinerUnaryLateIntervalPaperCutoffMachine_run graph demand draws []
  have lifted := StackIndexEmbedding.mountedReturn_run rawLateRouteSlots rawLateRouteTag .finish extra
    (base := RawLateRoute.m) (host := rawLateProgram h) (fun _ => rfl) native
  have enter : StackIndexEmbedding.mountedReturn rawLateRouteSlots rawLateRouteTag .finish extra baseStart =
      rawLateCfg h (some (.route RawLateRoute.main)) (rawLateTapes input [] [] [] [] [] result early suffix) := by
    apply congrArg (fun tapes : RawLateTapes => (⟨some (.route RawLateRoute.main),rawLateInitial,tapes⟩ : (RawLateHost h).Cfg))
    apply rawLateRouteMountedTapes
    intro i
    change (if i = 48 then input else []) = if i = 48 then input else if i = 49 then [] else if i = 50 then [] else []
    simp
  let done := rawLateTapes reply graphWord.reverse demandWord.reverse [] [] [] result early suffix
  have finish : StackIndexEmbedding.mountedReturn rawLateRouteSlots rawLateRouteTag .finish extra baseStop =
      rawLateCfg h (some .finish) done := by
    apply congrArg (fun tapes : RawLateTapes => (⟨some .finish,rawLateInitial,tapes⟩ : (RawLateHost h).Cfg))
    apply rawLateRouteMountedTapes
    intro i
    change (if i = 48 then reply else if i = 49 then graphWord.reverse else if i = 50 then demandWord.reverse
      else if i = 51 then [] else if i = 52 then [] else if i = 53 then [] else []) =
      if i = 48 then reply else if i = 49 then graphWord.reverse else if i = 50 then demandWord.reverse else []
    simp
  change EvalsToInTime (RawLateHost h).step
    (StackIndexEmbedding.mountedReturn rawLateRouteSlots rawLateRouteTag .finish extra baseStart)
    (some (StackIndexEmbedding.mountedReturn rawLateRouteSlots rawLateRouteTag .finish extra baseStop)) time at lifted
  rw [enter,finish] at lifted
  have halt : RawLateRun (h := h) (rawLateCfg h (some .finish) done)
      (steinerUnaryOriginalLateDecisionHalted h reply graphWord.reverse demandWord.reverse result early suffix) 1 := rawLateOne rfl
  exact rawLateThen lifted halt

private theorem rawLateGraphSafe {n : ℕ} (graph : List (Fin n × Fin n)) :
    rawLateSeparator ∉ steinerUnaryOriginalLateGraph graph := by
  intro member
  rcases List.mem_map.mp member with ⟨symbol,_,equal⟩
  cases equal

private theorem rawLateBitsSafe (bits : List Bool) : rawLateSeparator ∉ rawLateBits bits := by
  intro member
  rcases List.mem_map.mp member with ⟨bit,_,equal⟩
  cases equal

private theorem rawLateKeySafe (value : ℕ) :
    rawLateSeparator ∉ List.replicate value (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none] := by
  intro member
  rcases List.mem_append.mp member with tallies | ending
  · have equal := List.eq_of_mem_replicate tallies
    cases equal
  · have equal := List.mem_singleton.mp ending
    cases equal

private theorem rawLateDemandSafe {n : ℕ} (demand : Fin n × Fin n) :
    rawLateSeparator ∉ steinerUnaryOriginalLateDemand demand := by
  intro member
  change rawLateSeparator ∈
    (List.replicate demand.1.val (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]) ++
    (List.replicate demand.2.val (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]) at member
  rcases List.mem_append.mp member with left | right
  · exact rawLateKeySafe demand.1.val left
  · exact rawLateKeySafe demand.2.val right

private theorem rawLateHubSafe {n : ℕ} (draws : List (Fin n × ℕ)) : rawLateHubEnd ∉ encodeSteinerSeedIndexUnaryField draws := by
  intro member
  rcases List.mem_flatMap.mp member with ⟨draw,_,code⟩
  let tally := steinerGraphSeedWordSymbol (some true)
  let ending := steinerGraphSeedWordSymbol none
  let rowEnd : RawLateSymbol := .inr (.inr (.inl false))
  have separateTally : tally ≠ rawLateHubEnd := by decide
  have separateEnd : ending ≠ rawLateHubEnd := by decide
  have separateRow : rowEnd ≠ rawLateHubEnd := by decide
  change rawLateHubEnd ∈ List.replicate draw.1.val tally ++ ending :: (List.replicate draw.2 ending ++ [rowEnd]) at code
  rcases List.mem_append.mp code with tallies | remainder
  · exact separateTally (List.eq_of_mem_replicate tallies).symm
  rcases List.mem_cons.mp remainder with equal | excess
  · exact separateEnd equal.symm
  rcases List.mem_append.mp excess with lost | row
  · exact separateEnd (List.eq_of_mem_replicate lost).symm
  · exact separateRow (List.mem_singleton.mp row).symm

private theorem rawLateClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def rawLateSeedPayloadBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (steinerFinTM2PushBound (steinerUnaryGraphSeedChoicesMachine h)) *
    steinerUnaryGraphSeedChoicesPolynomial h

/-- Bound the complete original-input run at fixed height. The framing
cost and both native child bounds exclude the opaque following input. -/
noncomputable def steinerUnaryOriginalLateDecisionClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Y := rawLateSeedPayloadBound h
  steinerUnaryOriginalLateSeedStatusClock h + steinerUnaryLateIntervalPaperCutoffClock.comp (X+Y) +
    Polynomial.C 4*X + Polynomial.C 4*Y + Polynomial.C 20

private theorem rawLateClockEval (h x : ℕ) :
    (steinerUnaryOriginalLateDecisionClock h).eval x =
      (steinerUnaryOriginalLateSeedStatusClock h).eval x +
      steinerUnaryLateIntervalPaperCutoffClock.eval (x+(rawLateSeedPayloadBound h).eval x) +
      4*x+4*(rawLateSeedPayloadBound h).eval x+20 := by
  simp only [steinerUnaryOriginalLateDecisionClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C]

private theorem rawLateLiveChoices (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset h).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    (decoded : steinerGraphSeedFieldsOfTape h graph (tape.take (steinerBitBudget graph.toFinset h)) = some fields) :
    steinerUnaryGraphSeedChoicesAnswer h graph tape =
      encodeSteinerGraphSeedAllValuesPacket fields (.inl () :: rawLateBits (tape.drop (steinerBitBudget graph.toFinset h))) := by
  let budget := steinerBitBudget graph.toFinset h
  let saved := tape.take budget
  have enough' : budget ≤ tape.length := enough
  have size : saved.length = budget := by simp [saved,Nat.min_eq_left enough']
  let bits (i : Fin budget) := saved.get (Fin.cast size.symm i)
  have ofBits : List.ofFn bits = saved := by
    apply List.ext_getElem
    · simp [size]
    · intro i iBits iSaved
      simp only [List.getElem_ofFn,bits,List.get_eq_getElem,Fin.val_cast]
  have whole : List.ofFn bits ++ tape.drop budget = tape := by rw [ofBits,List.take_append_drop]
  have source := steinerUnaryGraphSeedChoicesAnswer_prefix h graph bits (tape.drop budget)
  rw [whole,ofBits] at source
  change steinerUnaryGraphSeedChoicesAnswer h graph tape =
    ((steinerGraphSeedFieldsOfTape h graph saved).map fun value =>
      encodeSteinerGraphSeedAllValuesPacket value (.inl () :: rawLateBits (tape.drop budget))).getD
        (.inl () :: rawLateBits (tape.drop budget)) at source
  rw [show steinerGraphSeedFieldsOfTape h graph saved = some fields from decoded] at source
  exact source

private theorem rawLateHubLength_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset h).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    (decoded : steinerGraphSeedFieldsOfTape h graph (tape.take (steinerBitBudget graph.toFinset h)) = some fields) :
    (encodeSteinerSeedIndexUnaryField fields.2.1).length ≤
      (rawLateSeedPayloadBound h).eval (encodeSteinerUnaryGraphSeedStart graph tape).length := by
  have native := steinerUnaryGraphSeedChoicesMachine_run h graph tape
  have growth := steinerFinTM2OutputLength_le (steinerUnaryGraphSeedChoicesMachine h) native
  have member : (encodeSteinerSeedIndexUnaryField fields.2.1).length ≤ (steinerUnaryGraphSeedChoicesAnswer h graph tape).length := by
    rw [rawLateLiveChoices h graph tape enough decoded]
    simp only [encodeSteinerGraphSeedAllValuesPacket,List.length_cons,List.length_append]
    omega
  exact member.trans (by
    simpa only [rawLateSeedPayloadBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryGraphSeedChoicesPolynomial_eval] using growth)

private theorem rawLateInit (h : ℕ) (input : RawLateWord) :
    initList (RawLateHost h) input = rawLateCfg h (some (.transfer .graph))
      (rawLateTapes [] [] [] [] [] [] [] [] input) := by
  apply congrArg (fun tapes : RawLateTapes => (⟨some (.transfer .graph),rawLateInitial,tapes⟩ : (RawLateHost h).Cfg))
  funext port
  change (if port = 56 then input else []) = _
  by_cases same : port = 56
  · subst port; rfl
  · simp [rawLateTapes,same]

set_option maxHeartbeats 2400000 in
/-- From the original graph, finite random tape and one revealed request,
obtain the exact seed outcome and, on success, the paper's late route.
The graph, request, seed words and following input retain their exact bytes. -/
noncomputable def steinerUnaryOriginalLateDecisionMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (suffix : RawLateWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let size := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length
    let result := steinerUnaryLateSeedStatusAnswer h graph tape
    let reply := ((steinerUnaryOriginalLateDecisionAnswer h graph demand tape).map
      (fun route => steinerUnaryLateIntervalRouteReply route [])).getD []
    RawLateRun (h := h) (initList (steinerUnaryOriginalLateDecisionMachine h) input)
      (steinerUnaryOriginalLateDecisionHalted h reply (steinerUnaryOriginalLateGraph graph).reverse
        (steinerUnaryOriginalLateDemand demand).reverse (steinerLateSeedStatusTag result.1 :: result.2.1) result.2.2 suffix)
      ((steinerUnaryOriginalLateDecisionClock h).eval size) := by
  intro input size result reply
  let graphWord := steinerUnaryOriginalLateGraph graph
  let demandWord := steinerUnaryOriginalLateDemand demand
  let bits := rawLateBits tape
  let seedWord := encodeSteinerUnaryGraphSeedStart graph tape
  let budget := steinerBitBudget graph.toFinset h
  have seedShape : seedWord = graphWord ++ rawLateSeparator :: bits := rawLateSourceFrame graph tape
  have source : input = graphWord ++ rawLateSeparator :: (bits ++ rawLateSeparator ::
      (demandWord ++ rawLateSeparator :: suffix)) := by
    simp only [input,encodeSteinerUnaryOriginalLateDecision,show encodeSteinerUnaryGraphSeedStart graph tape = _ from seedShape,
      List.append_assoc,List.cons_append,demandWord]
  have inputSize : size = graphWord.length+bits.length+demandWord.length+3 := by
    simp only [size,encodeSteinerUnaryOriginalLateDecision,show encodeSteinerUnaryGraphSeedStart graph tape = _ from seedShape,
      List.length_append,List.length_cons,List.length_nil,demandWord]
    omega
  have seedSize : seedWord.length = graphWord.length+bits.length+1 := by
    rw [seedShape]
    simp only [List.length_append,List.length_cons]
    omega
  have seedFits : seedWord.length ≤ size := by omega
  have timeSeed : (steinerUnaryOriginalLateSeedStatusClock h).eval seedWord.length ≤
      (steinerUnaryOriginalLateSeedStatusClock h).eval size :=
    rawLateClockMono (steinerUnaryOriginalLateSeedStatusClock h) seedFits
  let bound := (rawLateSeedPayloadBound h).eval size
  have start : initList (RawLateHost h) input = rawLateCfg h (some (.transfer .graph))
      (rawLateTapes [] [] [] [] [] [] [] [] (graphWord ++ rawLateSeparator :: (bits ++ rawLateSeparator ::
        (demandWord ++ rawLateSeparator :: suffix)))) := by
    rw [rawLateInit,source]
  have frames := rawLateReadFrames h graphWord bits demandWord suffix (rawLateGraphSafe graph)
    (rawLateBitsSafe tape) (rawLateDemandSafe demand)
  rw [← start] at frames
  have assembled := rawLatePackSeed h graphWord bits demandWord suffix
  rw [← seedShape] at assembled
  have seeded := rawLateReadSeed h graph tape demandWord.reverse suffix
  have initial := rawLateThen (rawLateThen frames assembled) seeded
  change RawLateRun (h := h) (initList (RawLateHost h) input)
    (rawLateCfg h (some .inspect) (rawLateTapes [] graphWord.reverse demandWord.reverse [] [] []
      (steinerLateSeedStatusTag result.1 :: result.2.1) result.2.2 suffix))
    (graphWord.length+2*bits.length+demandWord.length+4+(2*graphWord.length+3)+
      (steinerUnaryOriginalLateSeedStatusClock h).eval seedWord.length) at initial
  rw [rawLateClockEval]
  by_cases shortage : tape.length < budget
  · have short : tape.length < steinerBitBudget graph.toFinset h := shortage
    have status : result = (.sampleShort, [], []) := by
      simp only [result,steinerUnaryLateSeedStatusAnswer,short,ite_true]
    have noReply : reply = [] := by simp only [reply,steinerUnaryOriginalLateDecisionAnswer,short,ite_true,Option.map_none,Option.getD_none]
    rw [status] at initial
    rw [status,noReply]
    have finish := rawLateThen initial
      (rawLateNoRoute h graphWord.reverse demandWord.reverse [] [] suffix .sampleShort (by decide))
    refine ⟨finish.toEvalsTo, finish.steps_le_m.trans ?_⟩
    omega
  have enough : steinerBitBudget graph.toFinset h ≤ tape.length := Nat.le_of_not_gt shortage
  have long : ¬ tape.length < steinerBitBudget graph.toFinset h := shortage
  let external := tape.drop budget
  cases decoded : steinerGraphSeedFieldsOfTape h graph (tape.take (steinerBitBudget graph.toFinset h)) with
  | none =>
    have status : result = (.decoderShort, rawLateBits external, []) := by
      simp only [result,steinerUnaryLateSeedStatusAnswer,long,ite_false,decoded]
      rfl
    have noReply : reply = [] := by
      simp only [reply,steinerUnaryOriginalLateDecisionAnswer,long,ite_false,decoded,Option.map_none,Option.getD_none]
    rw [status] at initial
    rw [status,noReply]
    have finish := rawLateThen initial
      (rawLateNoRoute h graphWord.reverse demandWord.reverse (rawLateBits external) [] suffix .decoderShort (by decide))
    refine ⟨finish.toEvalsTo, finish.steps_le_m.trans ?_⟩
    omega
  | some fields =>
    let draws := rawLateDraws fields.2.1
    let hub := encodeSteinerSeedIndexUnaryField fields.2.1
    let following := encodeSteinerSeedIndexUnaryField fields.2.2.1 ++ steinerSeedIndexFieldEnd true ::
      (rawLateBits fields.2.2.2 ++ .inl () :: rawLateBits external)
    let early := (encodeSteinerGraphSeedEarlyValues fields.1).reverse
    let payload := hub ++ rawLateHubEnd :: following
    let archive := steinerLateSeedStatusTag .ready :: payload
    let packed := encodeSteinerUnaryLateIntervalPaperCutoff graph demand draws []
    let expected := steinerUnaryLateIntervalRouteReply
      (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset demand).card
        (hitHub graph.toFinset (draws.map Prod.fst).toFinset demand)) []
    have status : result = (.ready, payload, early) := by
      simp only [result,steinerUnaryLateSeedStatusAnswer,long,ite_false,decoded]
      rfl
    have typed : reply = expected := by
      simp only [reply,steinerUnaryOriginalLateDecisionAnswer,long,ite_false,decoded,Option.map_some,Option.getD_some]
      rfl
    have hubWord : encodeSteinerSeedIndexUnaryField draws = hub := rawLateDrawsWord fields.2.1
    have extract := rawLateReadHub h graphWord.reverse demandWord.reverse hub following early suffix (rawLateHubSafe fields.2.1)
    have packing := rawLatePackRoute h graphWord demandWord hub archive early suffix
    have packedShape : packed = graphWord ++ rawLateSeparator :: (hub ++ rawLateHubEnd :: (demandWord ++ [rawLateSeparator])) := by
      unfold packed encodeSteinerUnaryLateIntervalPaperCutoff encodeSteinerUnaryLateGraphDimension encodeSteinerUnarySeedHubRanks
      rw [hubWord]
      rfl
    change RawLateRun (h := h) _ (rawLateCfg h (some (.route RawLateRoute.main))
      (rawLateTapes (graphWord ++ rawLateSeparator :: (hub ++ rawLateHubEnd :: (demandWord ++ [rawLateSeparator])))
        [] [] [] [] [] archive early suffix)) _ at packing
    rw [← packedShape] at packing
    have classify := rawLateClassify h graph demand draws archive early suffix
    rw [status] at initial
    rw [status,typed]
    have whole := rawLateThen (rawLateThen (rawLateThen initial extract) packing) classify
    have hubFits : hub.length ≤ bound := (rawLateHubLength_le h graph tape enough decoded).trans
      (rawLateClockMono (rawLateSeedPayloadBound h) seedFits)
    have packedSize : packed.length = graphWord.length+demandWord.length+hub.length+3 := by
      rw [packedShape]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have fits : packed.length ≤ size+bound := by omega
    have timeRoute : steinerUnaryLateIntervalPaperCutoffClock.eval packed.length ≤
        steinerUnaryLateIntervalPaperCutoffClock.eval (size+bound) :=
      rawLateClockMono steinerUnaryLateIntervalPaperCutoffClock fits
    change steinerUnaryLateIntervalPaperCutoffClock.eval packed.length ≤
      steinerUnaryLateIntervalPaperCutoffClock.eval (size+(rawLateSeedPayloadBound h).eval size) at timeRoute
    change RawLateRun (h := h) _ _
      (graphWord.length+2*bits.length+demandWord.length+4+(2*graphWord.length+3)+
        (steinerUnaryOriginalLateSeedStatusClock h).eval seedWord.length+(3*hub.length+6)+
        (graphWord.length+demandWord.length+hub.length+6)+(steinerUnaryLateIntervalPaperCutoffClock.eval packed.length+1)) at whole
    refine ⟨whole.toEvalsTo, whole.steps_le_m.trans ?_⟩
    omega

end OnlineReachabilityPreservers
