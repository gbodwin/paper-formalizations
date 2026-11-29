import OnlineReachabilityPreservers.SteinerUnaryWeightedSharedTraceFrameMachine

/-! Execute the weighted trace starting with unary prices and the prepared request fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Encode the unary price table, shared paid arcs, and ordered demand fields. -/
def encodeSteinerUnaryWeightedNativeTrace {n : ℕ}
    (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) : List SteinerWeightedSharedTraceSymbol :=
  (encodeSteinerUnaryWeightedBoot prices).map steinerWeightedSharedTraceBootSymbol ++
    encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests

/-- The native trace reports the cuts in request order and returns the final weighted table. -/
def steinerUnaryWeightedNativeTraceAnswer {n : ℕ}
    (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) : List SteinerWeightedSharedTraceSymbol :=
  let total := steinerWeightedPriceTotal prices
  let supply := max 1 total
  let fuel := (supply.log2 + 1) * total + 1
  (steinerUnaryWeightedStoredTraceAnswer arcs supply.bits supply fuel requests
    (steinerWeightedInitialRowsFromPrices prices)).map steinerWeightedSharedTraceStoredSymbol

private abbrev PipelineSymbol := SteinerWeightedSharedTraceSymbol
private abbrev PipelineBoot := steinerUnaryWeightedBootMachine
private abbrev PipelineFrame := steinerUnaryWeightedSharedTraceFrameMachine
private abbrev PipelineTrace := steinerUnaryWeightedStoredTraceMachine

private instance : Fintype PipelineBoot.Λ := PipelineBoot.ΛFin
private instance : Fintype PipelineBoot.σ := PipelineBoot.σFin
private instance : Fintype PipelineFrame.Λ := PipelineFrame.ΛFin
private instance : Fintype PipelineFrame.σ := PipelineFrame.σFin
private instance : Fintype PipelineTrace.Λ := PipelineTrace.ΛFin
private instance : Fintype PipelineTrace.σ := PipelineTrace.σFin

private inductive PipelineMove where
  | feedPrices | saveSuffix | feedSuffix | saveBoot | feedBoot
  deriving DecidableEq

private instance : Fintype PipelineMove where
  elems := {.feedPrices,.saveSuffix,.feedSuffix,.saveBoot,.feedBoot}
  complete := by intro part; cases part <;> simp

private inductive PipelineLabel where
  | scan
  | move (part : PipelineMove)
  | boot (label : PipelineBoot.Λ)
  | frame (label : PipelineFrame.Λ)
  | trace (label : PipelineTrace.Λ)
  | finish
  deriving Fintype

private abbrev PipelineRegister := Option PipelineSymbol × PipelineBoot.σ × PipelineFrame.σ × PipelineTrace.σ
private abbrev PipelineCode := StackMachineTag.Program (Fin 74) PipelineSymbol PipelineLabel PipelineRegister
private abbrev PipelineTapes := Fin 74 → List PipelineSymbol

private def pipelineInput : Fin 74 := 72
private def pipelineScratch : Fin 74 := 73
private def pipelineAnswer : Fin 74 := 67

private def pipelineEmbed {k : ℕ} (fits : k ≤ 74) : Fin k ↪ Fin 74 where
  toFun i := i.castLE fits
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 74 → ℕ) same)

private def pipelineBootSlots : Fin 15 ↪ Fin 74 := pipelineEmbed (by decide)
private def pipelineTraceSlots : Fin 72 ↪ Fin 74 := pipelineEmbed (by decide)

-- The framer writes directly to the chronological solver's input tape.
private def pipelineFrameSlots : Fin 17 ↪ Fin 74 :=
  (pipelineEmbed (by decide)).trans (Equiv.swap (6 : Fin 74) 66).toEmbedding

private def pipelineInitial : PipelineRegister :=
  (none,PipelineBoot.initialState,PipelineFrame.initialState,PipelineTrace.initialState)
private def pipelineGoto (label : PipelineLabel) : PipelineCode :=
  load (fun _ => pipelineInitial) (goto fun _ => label)
private def pipelineHalt : PipelineCode := load (fun _ => pipelineInitial) halt
private def pipelinePop (port : Fin 74) (rest : PipelineCode) : PipelineCode :=
  pop port (fun _ seen => (seen,PipelineBoot.initialState,PipelineFrame.initialState,PipelineTrace.initialState)) rest
private def pipelineKeep (port : Fin 74) (rest : PipelineCode) : PipelineCode :=
  push port (fun r => r.1.getD (Sum.inl ())) rest
private def pipelineSeesBoundary : Option PipelineSymbol → Bool
  | some (.inl ()) => true
  | _ => false

private def pipelineBootTag :
    StackMachineTag SteinerWeightedBootSymbol PipelineSymbol PipelineBoot.Λ PipelineLabel PipelineBoot.σ PipelineRegister where
  writeSymbol := steinerWeightedSharedTraceBootSymbol
  readSymbol
    | .inr (.inl symbol) => some symbol
    | _ => none
  writeLabel := .boot
  writeRegister r := (none,r,PipelineFrame.initialState,PipelineTrace.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pipelineFrameTag :
    StackMachineTag PipelineSymbol PipelineSymbol PipelineFrame.Λ PipelineLabel PipelineFrame.σ PipelineRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister r := (none,PipelineBoot.initialState,r,PipelineTrace.initialState)
  readRegister r := r.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pipelineTraceTag :
    StackMachineTag SteinerWeightedStoredTraceSymbol PipelineSymbol PipelineTrace.Λ PipelineLabel PipelineTrace.σ PipelineRegister where
  writeSymbol := steinerWeightedSharedTraceStoredSymbol
  readSymbol
    | .inr (.inr symbol) => some symbol
    | _ => none
  writeLabel := .trace
  writeRegister r := (none,PipelineBoot.initialState,PipelineFrame.initialState,r)
  readRegister r := r.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pipelineSource : PipelineMove → Fin 74
  | .feedPrices | .feedSuffix | .feedBoot => pipelineScratch
  | .saveSuffix => pipelineInput
  | .saveBoot => 14

private def pipelineDestination : PipelineMove → Fin 74
  | .saveSuffix | .saveBoot => pipelineScratch
  | .feedPrices => 4
  | .feedSuffix | .feedBoot => 5

private def pipelineAfter : PipelineMove → PipelineLabel
  | .feedPrices => .boot PipelineBoot.main
  | .saveSuffix => .move .feedSuffix
  | .feedSuffix => .move .saveBoot
  | .saveBoot => .move .feedBoot
  | .feedBoot => .frame PipelineFrame.main

private def pipelineProgram : PipelineLabel → PipelineCode
  | .scan => pipelinePop pipelineInput <|
      branch (fun r => pipelineSeesBoundary r.1)
        (pipelineKeep pipelineInput (pipelineGoto (.move .feedPrices)))
        (branch (fun r => r.1.isSome) (pipelineKeep pipelineScratch (pipelineGoto .scan))
          (pipelineGoto (.move .feedPrices)))
  | .move part => pipelinePop (pipelineSource part) <| branch (fun r => r.1.isSome)
      (pipelineKeep (pipelineDestination part) (pipelineGoto (.move part)))
      (pipelineGoto (pipelineAfter part))
  | .boot label => StackIndexEmbedding.statement pipelineBootSlots
      (pipelineBootTag.returningStatement (.move .saveSuffix) (PipelineBoot.m label))
  | .frame label => StackIndexEmbedding.statement pipelineFrameSlots
      (pipelineFrameTag.returningStatement (.trace PipelineTrace.main) (PipelineFrame.m label))
  | .trace label => StackIndexEmbedding.statement pipelineTraceSlots
      (pipelineTraceTag.returningStatement .finish (PipelineTrace.m label))
  | .finish => pipelineHalt

/-- Run startup, chronological framing, and the stored weighted solver on one native machine. -/
abbrev steinerUnaryWeightedNativeTraceMachine : FinTM2 where
  K := Fin 74
  Γ _ := PipelineSymbol
  Λ := PipelineLabel
  σ := PipelineRegister
  k₀ := pipelineInput
  k₁ := pipelineAnswer
  m := pipelineProgram
  main := .scan
  initialState := pipelineInitial

private def pipelineCfg (label : Option PipelineLabel) (tapes : PipelineTapes) :
    steinerUnaryWeightedNativeTraceMachine.Cfg :=
  ⟨label,pipelineInitial,tapes⟩

private abbrev PipelineRun (a b : steinerUnaryWeightedNativeTraceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedNativeTraceMachine.step a (some b) time

private def pipelineOne {a b : steinerUnaryWeightedNativeTraceMachine.Cfg}
    (step : steinerUnaryWeightedNativeTraceMachine.step a = some b) : PipelineRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def pipelineThen {a b c : steinerUnaryWeightedNativeTraceMachine.Cfg} {x y : ℕ}
    (first : PipelineRun a b x) (next : PipelineRun b c y) : PipelineRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def pipelineWithin {a b : steinerUnaryWeightedNativeTraceMachine.Cfg} {x y : ℕ}
    (run : PipelineRun a b x) (fits : x ≤ y) : PipelineRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem pipelineApart (part : PipelineMove) : pipelineSource part ≠ pipelineDestination part := by
  cases part <;> decide

private theorem pipelineMoveOne (part : PipelineMove) (symbol : PipelineSymbol) (rest : List PipelineSymbol)
    (tapes : PipelineTapes) :
    steinerUnaryWeightedNativeTraceMachine.step
      (pipelineCfg (some (.move part)) (Function.update tapes (pipelineSource part) (symbol::rest))) =
      some (pipelineCfg (some (.move part))
        (Function.update (Function.update tapes (pipelineDestination part) (symbol::tapes (pipelineDestination part)))
          (pipelineSource part) rest)) := by
  change some (TM2.stepAux (pipelineProgram (.move part)) pipelineInitial
    (Function.update tapes (pipelineSource part) (symbol::rest))) = _
  simp only [pipelineProgram,pipelinePop,pipelineKeep,pipelineGoto,TM2.stepAux,Function.update_self,
    Function.update_idem,List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true]
  rw [Function.update_of_ne (pipelineApart part).symm,Function.update_comm (pipelineApart part)]
  rfl

private theorem pipelineMoveEnd (part : PipelineMove) (tapes : PipelineTapes) :
    steinerUnaryWeightedNativeTraceMachine.step
      (pipelineCfg (some (.move part)) (Function.update tapes (pipelineSource part) [])) =
      some (pipelineCfg (some (pipelineAfter part)) (Function.update tapes (pipelineSource part) [])) := by
  change some (TM2.stepAux (pipelineProgram (.move part)) pipelineInitial
    (Function.update tapes (pipelineSource part) [])) = _
  simp only [pipelineProgram,pipelinePop,pipelineGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rfl

private def pipelineMove (part : PipelineMove) (data : List PipelineSymbol) (tapes : PipelineTapes) :
    PipelineRun (pipelineCfg (some (.move part)) (Function.update tapes (pipelineSource part) data))
      (pipelineCfg (some (pipelineAfter part)) (Function.update
        (Function.update tapes (pipelineDestination part) (data.reverse++tapes (pipelineDestination part)))
        (pipelineSource part) [])) (data.length+1) := by
  induction data generalizing tapes with
  | nil =>
    simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,Function.update_eq_self] using
      pipelineOne (pipelineMoveEnd part tapes)
  | cons symbol data ih =>
    have first := pipelineOne (pipelineMoveOne part symbol data tapes)
    have next := ih (Function.update tapes (pipelineDestination part) (symbol::tapes (pipelineDestination part)))
    simpa only [Function.update_self,Function.update_idem,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_comm] using pipelineThen first next

private theorem pipelineScanOne (symbol : SteinerWeightedBootSymbol) (rest : List PipelineSymbol) (tapes : PipelineTapes) :
    steinerUnaryWeightedNativeTraceMachine.step (pipelineCfg (some .scan)
      (Function.update tapes pipelineInput (steinerWeightedSharedTraceBootSymbol symbol::rest))) =
      some (pipelineCfg (some .scan) (Function.update
        (Function.update tapes pipelineScratch (steinerWeightedSharedTraceBootSymbol symbol::tapes pipelineScratch))
        pipelineInput rest)) := by
  change some (TM2.stepAux (pipelineProgram .scan) pipelineInitial
    (Function.update tapes pipelineInput (steinerWeightedSharedTraceBootSymbol symbol::rest))) = _
  have apart : pipelineInput ≠ pipelineScratch := by decide
  simp only [pipelineProgram,pipelinePop,pipelineKeep,pipelineGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,Bool.cond_false,
    steinerWeightedSharedTraceBootSymbol,pipelineSeesBoundary,Function.update_of_ne apart.symm,Function.update_comm apart]
  rfl

private theorem pipelineScanEnd (rest : List PipelineSymbol) (tapes : PipelineTapes) :
    steinerUnaryWeightedNativeTraceMachine.step
      (pipelineCfg (some .scan) (Function.update tapes pipelineInput (Sum.inl ()::rest))) =
      some (pipelineCfg (some (.move .feedPrices)) (Function.update tapes pipelineInput (Sum.inl ()::rest))) := by
  change some (TM2.stepAux (pipelineProgram .scan) pipelineInitial (Function.update tapes pipelineInput (Sum.inl ()::rest))) = _
  simp only [pipelineProgram,pipelinePop,pipelineKeep,pipelineGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,Option.getD_some,pipelineSeesBoundary,Bool.cond_true]
  rfl

private def pipelineScan (prices : List SteinerWeightedBootSymbol) (rest : List PipelineSymbol) (tapes : PipelineTapes) :
    PipelineRun (pipelineCfg (some .scan) (Function.update tapes pipelineInput
        (prices.map steinerWeightedSharedTraceBootSymbol++Sum.inl ()::rest)))
      (pipelineCfg (some (.move .feedPrices)) (Function.update
        (Function.update tapes pipelineScratch ((prices.map steinerWeightedSharedTraceBootSymbol).reverse++tapes pipelineScratch))
        pipelineInput (Sum.inl ()::rest))) (prices.length+1) := by
  induction prices generalizing tapes with
  | nil =>
    simpa only [List.map_nil,List.nil_append,List.reverse_nil,List.length_nil,Nat.zero_add,Function.update_eq_self] using
      pipelineOne (pipelineScanEnd rest tapes)
  | cons symbol prices ih =>
    have first := pipelineOne (pipelineScanOne symbol (prices.map steinerWeightedSharedTraceBootSymbol++Sum.inl ()::rest) tapes)
    have next := ih (Function.update tapes pipelineScratch (steinerWeightedSharedTraceBootSymbol symbol::tapes pipelineScratch))
    simpa only [Function.update_self,Function.update_idem,List.map_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using pipelineThen first next

private theorem pipelineInit (word : List PipelineSymbol) :
    initList steinerUnaryWeightedNativeTraceMachine word =
      pipelineCfg (some .scan) (Function.update (fun _ => []) pipelineInput word) := by
  apply congrArg (fun tapes : PipelineTapes => (⟨some .scan,pipelineInitial,tapes⟩ : steinerUnaryWeightedNativeTraceMachine.Cfg))
  funext i
  by_cases atInput : i = pipelineInput
  · subst i; rfl
  · simp [steinerUnaryWeightedNativeTraceMachine,atInput]

private theorem pipelineDone (word : List PipelineSymbol) :
    haltList steinerUnaryWeightedNativeTraceMachine word =
      pipelineCfg none (Function.update (fun _ => []) pipelineAnswer word) := by
  apply congrArg (fun tapes : PipelineTapes => (⟨none,pipelineInitial,tapes⟩ : steinerUnaryWeightedNativeTraceMachine.Cfg))
  funext i
  by_cases atOutput : i = pipelineAnswer
  · subst i; rfl
  · simp [steinerUnaryWeightedNativeTraceMachine,atOutput]

private def pipelineHaltRun (word : List PipelineSymbol) :
    PipelineRun (pipelineCfg (some .finish) (Function.update (fun _ => []) pipelineAnswer word))
      (pipelineCfg none (Function.update (fun _ => []) pipelineAnswer word)) 1 :=
  pipelineOne rfl

private def pipelineMoveFromEmpty (part : PipelineMove) (data : List PipelineSymbol) (tapes : PipelineTapes)
    (empty : tapes (pipelineSource part) = []) :
    PipelineRun (pipelineCfg (some (.move part)) (Function.update tapes (pipelineSource part) data))
      (pipelineCfg (some (pipelineAfter part)) (Function.update tapes (pipelineDestination part)
        (data.reverse++tapes (pipelineDestination part)))) (data.length+1) := by
  let after := Function.update tapes (pipelineDestination part) (data.reverse++tapes (pipelineDestination part))
  have clean : after (pipelineSource part) = [] :=
    (Function.update_of_ne (pipelineApart part) _ _).trans empty
  have same : Function.update after (pipelineSource part) [] = after :=
    (congrArg (Function.update after (pipelineSource part)) clean.symm).trans (Function.update_eq_self _ _)
  have run := pipelineMove part data tapes
  change PipelineRun _ (pipelineCfg (some (pipelineAfter part)) (Function.update after (pipelineSource part) [])) _ at run
  rw [same] at run
  exact run

private def pipelineEmpty : PipelineTapes := fun _ => []

private def pipelinePreparePrices (prices : List SteinerWeightedBootSymbol) (rest : List PipelineSymbol) :
    let priceBytes := prices.map steinerWeightedSharedTraceBootSymbol
    let suffix : List PipelineSymbol := Sum.inl ()::rest
    let waiting := Function.update pipelineEmpty pipelineInput suffix
    PipelineRun (pipelineCfg (some .scan) (Function.update pipelineEmpty pipelineInput (priceBytes++suffix)))
      (pipelineCfg (some (.boot PipelineBoot.main)) (Function.update waiting 4 priceBytes))
      (2*prices.length+2) := by
  let priceBytes := prices.map steinerWeightedSharedTraceBootSymbol
  let suffix : List PipelineSymbol := Sum.inl ()::rest
  let waiting := Function.update pipelineEmpty pipelineInput suffix
  have scan := pipelineScan prices rest pipelineEmpty
  have blank : pipelineEmpty pipelineScratch = [] := rfl
  rw [blank,List.append_nil] at scan
  have apart : pipelineScratch ≠ pipelineInput := by decide
  have feed := pipelineMoveFromEmpty .feedPrices priceBytes.reverse waiting rfl
  change PipelineRun (pipelineCfg (some .scan) (Function.update pipelineEmpty pipelineInput (priceBytes++suffix)))
    (pipelineCfg (some (.move .feedPrices)) (Function.update
      (Function.update pipelineEmpty pipelineScratch priceBytes.reverse) pipelineInput suffix)) _ at scan
  rw [Function.update_comm apart] at scan
  change PipelineRun (pipelineCfg (some (.move .feedPrices)) (Function.update waiting pipelineScratch priceBytes.reverse))
    (pipelineCfg (some (.boot PipelineBoot.main)) (Function.update waiting 4 (priceBytes.reverse.reverse++[]))) _ at feed
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at feed
  apply pipelineWithin (pipelineThen scan feed)
  have length : priceBytes.length = prices.length := List.length_map ..
  omega

private def pipelinePrepareFrame (boot suffix : List PipelineSymbol) :
    PipelineRun (pipelineCfg (some (.move .saveSuffix))
        (Function.update (Function.update pipelineEmpty pipelineInput suffix) 14 boot))
      (pipelineCfg (some (.frame PipelineFrame.main)) (Function.update pipelineEmpty 5 (boot++suffix)))
      (2*boot.length+2*suffix.length+4) := by
  let bootOnly := Function.update pipelineEmpty 14 boot
  let suffixOnly := Function.update pipelineEmpty 5 suffix
  have saveSuffix := pipelineMoveFromEmpty .saveSuffix suffix bootOnly rfl
  change PipelineRun (pipelineCfg (some (.move .saveSuffix)) (Function.update bootOnly pipelineInput suffix))
    (pipelineCfg (some (.move .feedSuffix)) (Function.update bootOnly pipelineScratch (suffix.reverse++[]))) _ at saveSuffix
  rw [List.append_nil] at saveSuffix
  have feedSuffix := pipelineMoveFromEmpty .feedSuffix suffix.reverse bootOnly rfl
  change PipelineRun (pipelineCfg (some (.move .feedSuffix)) (Function.update bootOnly pipelineScratch suffix.reverse))
    (pipelineCfg (some (.move .saveBoot)) (Function.update bootOnly 5 (suffix.reverse.reverse++[]))) _ at feedSuffix
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at feedSuffix
  have saveBoot := pipelineMoveFromEmpty .saveBoot boot suffixOnly rfl
  change PipelineRun (pipelineCfg (some (.move .saveBoot)) (Function.update suffixOnly 14 boot))
    (pipelineCfg (some (.move .feedBoot)) (Function.update suffixOnly pipelineScratch (boot.reverse++[]))) _ at saveBoot
  rw [List.append_nil] at saveBoot
  have feedBoot := pipelineMoveFromEmpty .feedBoot boot.reverse suffixOnly rfl
  change PipelineRun (pipelineCfg (some (.move .feedBoot)) (Function.update suffixOnly pipelineScratch boot.reverse))
    (pipelineCfg (some (.frame PipelineFrame.main)) (Function.update suffixOnly 5 (boot.reverse.reverse++suffix))) _ at feedBoot
  simp only [List.reverse_reverse,List.length_reverse,suffixOnly,Function.update_idem] at feedBoot
  unfold bootOnly at saveSuffix feedSuffix
  unfold suffixOnly at saveBoot
  have inputFirst : (14 : Fin 74) ≠ pipelineInput := by decide
  have bootFirst : (14 : Fin 74) ≠ 5 := by decide
  rw [Function.update_comm inputFirst] at saveSuffix
  rw [Function.update_comm bootFirst] at feedSuffix
  exact pipelineWithin (pipelineThen (pipelineThen (pipelineThen saveSuffix feedSuffix) saveBoot) feedBoot) (by omega)

private theorem pipelineMount {K A L S : Type} [DecidableEq K] (slot : K ↪ Fin 74)
    (tag : StackMachineTag A PipelineSymbol L PipelineLabel S PipelineRegister) (returnTo : PipelineLabel)
    (passive : PipelineTapes) (unoccupied : ∀ i, passive (slot i) = [])
    (cfg : TM2.Cfg (fun _ : K => A) L S) (port : K) (word : List A) (label : PipelineLabel)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = pipelineInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo passive cfg =
      pipelineCfg (some label) (Function.update passive (slot port) (word.map tag.writeSymbol)) :=
  StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo passive unoccupied cfg port word label _
    atLabel atRegister atTapes

private noncomputable def pipelineRunBoot {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (suffix : List PipelineSymbol) :
    let input := encodeSteinerUnaryWeightedBoot prices
    let output := steinerUnaryWeightedBootAnswer prices
    let waiting := Function.update pipelineEmpty pipelineInput suffix
    PipelineRun (pipelineCfg (some (.boot PipelineBoot.main))
      (Function.update waiting 4 (input.map steinerWeightedSharedTraceBootSymbol)))
      (pipelineCfg (some (.move .saveSuffix)) (Function.update waiting 14 (output.map steinerWeightedSharedTraceBootSymbol)))
      (steinerUnaryWeightedBootTime input.length) := by
  let input := encodeSteinerUnaryWeightedBoot prices
  let output := steinerUnaryWeightedBootAnswer prices
  let passive := Function.update pipelineEmpty pipelineInput suffix
  have vacant (i : Fin 15) : passive (pipelineBootSlots i) = [] := by
    have outside : pipelineBootSlots i ≠ pipelineInput := by
      intro same
      have impossible := congrArg Fin.val same
      change i.val = 72 at impossible
      omega
    exact Function.update_of_ne outside _ _
  have first := pipelineMount pipelineBootSlots pipelineBootTag (.move .saveSuffix) passive vacant
    (initList PipelineBoot input) 4 input (.boot PipelineBoot.main) rfl rfl (fun _ => rfl)
  have last := pipelineMount pipelineBootSlots pipelineBootTag (.move .saveSuffix) passive vacant
    (haltList PipelineBoot output) 14 output (.move .saveSuffix) rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run pipelineBootSlots pipelineBootTag (.move .saveSuffix) passive
    (base := PipelineBoot.m) (host := pipelineProgram) (fun _ => rfl) (steinerUnaryWeightedBootMachine_run prices)
  rw [first,last] at run
  exact run

private noncomputable def pipelineRunFrame {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let input := encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests
    let output := steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests
    PipelineRun (pipelineCfg (some (.frame PipelineFrame.main)) (Function.update pipelineEmpty 5 input))
      (pipelineCfg (some (.trace PipelineTrace.main)) (Function.update pipelineEmpty 66 output))
      (steinerUnaryWeightedSharedTraceFrameTime input.length) := by
  let input := encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests
  let output := steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests
  let back := PipelineLabel.trace PipelineTrace.main
  have first := pipelineMount pipelineFrameSlots pipelineFrameTag back pipelineEmpty (fun _ => rfl)
    (initList PipelineFrame input) 5 input (.frame PipelineFrame.main) rfl rfl (fun _ => rfl)
  have last := pipelineMount pipelineFrameSlots pipelineFrameTag back pipelineEmpty (fun _ => rfl)
    (haltList PipelineFrame output) 6 output back rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run pipelineFrameSlots pipelineFrameTag back pipelineEmpty
    (base := PipelineFrame.m) (host := pipelineProgram) (fun _ => rfl)
      (steinerUnaryWeightedSharedTraceFrameMachine_run prices arcs requests)
  rw [first,last] at run
  have inputSlot : pipelineFrameSlots 5 = 5 := by decide
  have outputSlot : pipelineFrameSlots 6 = 66 := by decide
  change PipelineRun (pipelineCfg (some (.frame PipelineFrame.main))
      (Function.update pipelineEmpty (pipelineFrameSlots 5) (input.map id)))
    (pipelineCfg (some back) (Function.update pipelineEmpty (pipelineFrameSlots 6) (output.map id)))
    (steinerUnaryWeightedSharedTraceFrameTime input.length) at run
  simp only [List.map_id,inputSlot,outputSlot] at run
  exact run

private noncomputable def pipelineRunTrace {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let input := steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests
    let output := steinerUnaryWeightedNativeTraceAnswer prices arcs requests
    PipelineRun (pipelineCfg (some (.trace PipelineTrace.main)) (Function.update pipelineEmpty 66 input))
      (pipelineCfg (some .finish) (Function.update pipelineEmpty pipelineAnswer output))
      (steinerUnaryWeightedStoredTraceTime input.length) := by
  let total := steinerWeightedPriceTotal prices
  let supply := max 1 total
  let fuel := (supply.log2+1)*total+1
  let initial := steinerWeightedInitialRowsFromPrices prices
  let input := encodeSteinerUnaryWeightedStoredTrace arcs supply.bits supply fuel requests initial
  let output := steinerUnaryWeightedStoredTraceAnswer arcs supply.bits supply fuel requests initial
  have first := pipelineMount pipelineTraceSlots pipelineTraceTag .finish pipelineEmpty (fun _ => rfl)
    (initList PipelineTrace input) 66 input (.trace PipelineTrace.main) rfl rfl (fun _ => rfl)
  have last := pipelineMount pipelineTraceSlots pipelineTraceTag .finish pipelineEmpty (fun _ => rfl)
    (haltList PipelineTrace output) 67 output .finish rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run pipelineTraceSlots pipelineTraceTag .finish pipelineEmpty
    (base := PipelineTrace.m) (host := pipelineProgram) (fun _ => rfl)
      (steinerUnaryWeightedStoredTraceMachine_run arcs supply.bits supply fuel requests initial)
  rw [first,last] at run
  change PipelineRun _ _ (steinerUnaryWeightedStoredTraceTime input.length) at run
  exact pipelineWithin run (by rw [show (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests).length = input.length
    from List.length_map ..])

/-- There is one copy of the shared graph and demand suffix throughout startup. -/
def steinerUnaryWeightedNativeTraceFrameBound (size : ℕ) : ℕ := size^2+6*size+6

/-- The chronological frame formed from the price input and request suffix has polynomial length. -/
def steinerUnaryWeightedNativeTracePacketBound (size : ℕ) : ℕ :=
  let frame := steinerUnaryWeightedNativeTraceFrameBound size
  2*frame^2+10*frame

private theorem pipelineSizes {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let X := (encodeSteinerUnaryWeightedNativeTrace prices arcs requests).length
    let B := (encodeSteinerUnaryWeightedBoot prices).length
    let F := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
    let E := (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests).length
    B ≤ X ∧ F ≤ steinerUnaryWeightedNativeTraceFrameBound X ∧ E ≤ steinerUnaryWeightedNativeTracePacketBound X := by
  let X := (encodeSteinerUnaryWeightedNativeTrace prices arcs requests).length
  let B := (encodeSteinerUnaryWeightedBoot prices).length
  let I := (encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests).length
  let F := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
  let O := (steinerUnaryWeightedBootAnswer prices).length
  have given : X = B+I := by
    simp only [X,B,I,encodeSteinerUnaryWeightedNativeTrace,List.length_append,List.length_map]
  have framed : F = O+I := by
    simp only [F,O,I,encodeSteinerUnaryWeightedSharedTraceFrame,List.length_append,List.length_map]
  have Bfit : B ≤ X := by omega
  have Ofit : O ≤ B^2+5*B+6 := steinerUnaryWeightedBootAnswer_length_le prices
  have Osquare : B^2 ≤ X^2 := Nat.pow_le_pow_left Bfit 2
  have Ffit : F ≤ steinerUnaryWeightedNativeTraceFrameBound X := by
    unfold steinerUnaryWeightedNativeTraceFrameBound
    omega
  have Efit := steinerUnaryWeightedSharedTraceFrameAnswer_length_le prices arcs requests
  refine ⟨Bfit,Ffit,Efit.trans ?_⟩
  let limit := steinerUnaryWeightedNativeTraceFrameBound X
  change 2*F^2+10*F ≤ 2*limit^2+10*limit
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Ffit 2)) (Nat.mul_le_mul_left _ Ffit)

private theorem pipelineEval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b ordered
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

/-- The complete cut archive and final table fit in a polynomial in the original unary input. -/
theorem steinerUnaryWeightedNativeTraceAnswer_length_le {n : ℕ}
    (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let E := steinerUnaryWeightedNativeTracePacketBound (encodeSteinerUnaryWeightedNativeTrace prices arcs requests).length
    let G := steinerUnaryWeightedStoredTableGrowth
    let Z := E+G E
    (steinerUnaryWeightedNativeTraceAnswer prices arcs requests).length ≤ E*(G Z+Z*(Z+1)+1)+G E+1 := by
  let x := (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests).length
  let E := steinerUnaryWeightedNativeTracePacketBound (encodeSteinerUnaryWeightedNativeTrace prices arcs requests).length
  let G := steinerUnaryWeightedStoredTableGrowth
  have growth : Monotone G := by
    intro a b order
    change a*(a*(2*a+1)+7*a+6) ≤ b*(b*(2*b+1)+7*b+6)
    gcongr
  have frames : x ≤ E := (pipelineSizes prices arcs requests).2.2
  have work : x+G x ≤ E+G E := Nat.add_le_add frames (growth frames)
  have archive : (x+G x)*(x+G x+1) ≤ (E+G E)*(E+G E+1) :=
    Nat.mul_le_mul work (Nat.add_le_add_right work 1)
  let total := steinerWeightedPriceTotal prices
  let supply := max 1 total
  let fuel := (supply.log2+1)*total+1
  have size := steinerUnaryWeightedStoredTraceAnswer_length_le arcs supply.bits supply fuel requests
    (steinerWeightedInitialRowsFromPrices prices)
  have bytes : (steinerUnaryWeightedNativeTraceAnswer prices arcs requests).length ≤
      x*(G (x+G x)+(x+G x)*(x+G x+1)+1)+G x+1 := by
    simpa only [steinerUnaryWeightedNativeTraceAnswer,steinerUnaryWeightedSharedTraceFrameAnswer,x,List.length_map] using size
  apply bytes.trans
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul frames (Nat.add_le_add_right (Nat.add_le_add (growth work) archive) 1)) (growth frames)) 1

private theorem pipelineBootClock_eval (size : ℕ) :
    steinerUnaryWeightedBootMachine_polytime.time.eval size = steinerUnaryWeightedBootTime size := by
  simp only [steinerUnaryWeightedBootMachine_polytime,steinerUnaryWeightedBootTime,
    steinerUnaryWeightedControlsMachine_polytime,steinerUnaryWeightedControlsTime,
    steinerUnaryThinLoadFuelMachine_polytime,steinerUnaryThinLoadFuelTime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]

private theorem pipelineFrameClock_eval (size : ℕ) :
    steinerUnaryWeightedSharedTraceFrameMachine_polytime.time.eval size = steinerUnaryWeightedSharedTraceFrameTime size := by
  simp only [steinerUnaryWeightedSharedTraceFrameMachine_polytime,steinerUnaryWeightedSharedTraceFrameTime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private theorem pipelineTraceClock_eval (size : ℕ) :
    steinerUnaryWeightedStoredTraceMachine_polytime.time.eval size = steinerUnaryWeightedStoredTraceTime size := by
  simp only [steinerUnaryWeightedStoredTraceMachine_polytime,steinerUnaryWeightedStoredTraceTime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerUnaryWeightedStoredTableGrowth]
  rfl

/-- The transition polynomial includes native startup, framing, chronological solve and tape transfers. -/
noncomputable def steinerUnaryWeightedNativeTraceClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let F := X^2+Polynomial.C 6*X+Polynomial.C 6
  let E := Polynomial.C 2*F^2+Polynomial.C 10*F
  steinerUnaryWeightedBootMachine_polytime.time +
    steinerUnaryWeightedSharedTraceFrameMachine_polytime.time.comp F +
    steinerUnaryWeightedStoredTraceMachine_polytime.time.comp E + Polynomial.C 2*F + Polynomial.C 7

private theorem pipelineClock_eval (size : ℕ) :
    let F := steinerUnaryWeightedNativeTraceFrameBound size
    let E := steinerUnaryWeightedNativeTracePacketBound size
    steinerUnaryWeightedNativeTraceClock.eval size =
      steinerUnaryWeightedBootTime size+steinerUnaryWeightedSharedTraceFrameTime F+
        steinerUnaryWeightedStoredTraceTime E+2*F+7 := by
  simp only [steinerUnaryWeightedNativeTraceClock,steinerUnaryWeightedNativeTraceFrameBound,
    steinerUnaryWeightedNativeTracePacketBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,pipelineBootClock_eval,pipelineFrameClock_eval,pipelineTraceClock_eval]

/-- The machine computes the exact chronological result starting from unary prices and prepared demands. -/
noncomputable def steinerUnaryWeightedNativeTraceMachine_run {n : ℕ}
    (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let input := encodeSteinerUnaryWeightedNativeTrace prices arcs requests
    TM2OutputsInTime steinerUnaryWeightedNativeTraceMachine input (some (steinerUnaryWeightedNativeTraceAnswer prices arcs requests))
      (steinerUnaryWeightedNativeTraceClock.eval input.length) := by
  let input := encodeSteinerUnaryWeightedNativeTrace prices arcs requests
  let output := steinerUnaryWeightedNativeTraceAnswer prices arcs requests
  let priceWord := encodeSteinerUnaryWeightedBoot prices
  let bootOutput := (steinerUnaryWeightedBootAnswer prices).map steinerWeightedSharedTraceBootSymbol
  let suffix := encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests
  let sharedInput := encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests
  let traceInput := steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests
  let X := input.length
  let F := steinerUnaryWeightedNativeTraceFrameBound X
  let E := steinerUnaryWeightedNativeTracePacketBound X
  have suffixShape : suffix = Sum.inl ()::suffix.tail := rfl
  have first := pipelinePreparePrices priceWord suffix.tail
  change PipelineRun
    (pipelineCfg (some .scan) (Function.update pipelineEmpty pipelineInput
      (priceWord.map steinerWeightedSharedTraceBootSymbol++Sum.inl ()::suffix.tail)))
    (pipelineCfg (some (.boot PipelineBoot.main)) (Function.update
      (Function.update pipelineEmpty pipelineInput (Sum.inl ()::suffix.tail)) 4
      (priceWord.map steinerWeightedSharedTraceBootSymbol)))
      (2*priceWord.length+2) at first
  rw [← suffixShape] at first
  have boot := pipelineRunBoot prices suffix
  have copy := pipelinePrepareFrame bootOutput suffix
  have framed := pipelineRunFrame prices arcs requests
  have solved := pipelineRunTrace prices arcs requests
  have last := pipelineHaltRun output
  have all := pipelineThen (pipelineThen (pipelineThen (pipelineThen (pipelineThen first boot) copy) framed) solved) last
  obtain ⟨given,frame,packets⟩ := pipelineSizes prices arcs requests
  have bootBound : steinerUnaryWeightedBootTime priceWord.length ≤ steinerUnaryWeightedBootTime X := by
    rw [← pipelineBootClock_eval,← pipelineBootClock_eval]
    exact pipelineEval_mono _ given
  have frameBound : steinerUnaryWeightedSharedTraceFrameTime sharedInput.length ≤ steinerUnaryWeightedSharedTraceFrameTime F := by
    rw [← pipelineFrameClock_eval,← pipelineFrameClock_eval]
    exact pipelineEval_mono _ frame
  have traceBound : steinerUnaryWeightedStoredTraceTime traceInput.length ≤ steinerUnaryWeightedStoredTraceTime E := by
    rw [← pipelineTraceClock_eval,← pipelineTraceClock_eval]
    exact pipelineEval_mono _ packets
  have wholeLength : X = priceWord.length+suffix.length := by
    simp only [X,input,encodeSteinerUnaryWeightedNativeTrace,priceWord,suffix,List.length_append,List.length_map]
  change priceWord.length ≤ X at given
  have priceSquare : priceWord.length^2 ≤ X^2 := Nat.pow_le_pow_left given 2
  change PipelineRun (initList _ input) (haltList _ output) (steinerUnaryWeightedNativeTraceClock.eval X)
  rw [pipelineInit,pipelineDone,pipelineClock_eval]
  apply pipelineWithin all
  change 2*priceWord.length+2+steinerUnaryWeightedBootTime priceWord.length+
      (2*bootOutput.length+2*suffix.length+4)+steinerUnaryWeightedSharedTraceFrameTime sharedInput.length+
      steinerUnaryWeightedStoredTraceTime traceInput.length+1 ≤
    steinerUnaryWeightedBootTime X+steinerUnaryWeightedSharedTraceFrameTime F+steinerUnaryWeightedStoredTraceTime E+2*F+7
  have bootSize : bootOutput.length ≤ priceWord.length^2+5*priceWord.length+6 := by
    change ((steinerUnaryWeightedBootAnswer prices).map steinerWeightedSharedTraceBootSymbol).length ≤ _
    rw [List.length_map]
    exact steinerUnaryWeightedBootAnswer_length_le prices
  have cap : F = X^2+6*X+6 := rfl
  omega

/-- The compact unary price and demand input can run the full weighted trace in native polynomial time. -/
noncomputable def steinerUnaryWeightedNativeTraceMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) × List (Fin n × Fin n) ×
        List (WeightedNetworkRequestRows (Fin n)) => encodeSteinerUnaryWeightedNativeTrace request.2.1 request.2.2.1 request.2.2.2)
      id (fun request => steinerUnaryWeightedNativeTraceAnswer request.2.1 request.2.2.1 request.2.2.2) where
  tm := steinerUnaryWeightedNativeTraceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedNativeTraceClock
  outputsFun request := by
    rcases request with ⟨n,prices,arcs,requests⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryWeightedNativeTraceMachine_run prices arcs requests

end OnlineReachabilityPreservers
