import OnlineReachabilityPreservers.SteinerUnaryLateGraphDimensionMachine
import OnlineReachabilityPreservers.SteinerUnarySeedHubPreparationMachine

/-! Route one original request from its graph and the decoded native hub field. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DecodedLateSymbol := SteinerGraphSeedStartSymbol
private abbrev DecodedLateWord := List DecodedLateSymbol
private abbrev DecodedLateDimension := steinerUnaryLateGraphDimensionMachine
private abbrev DecodedLateSample := steinerUnarySeedHubPreparationMachine
private abbrev DecodedLateAll := steinerUnaryAllVertexCandidatesMachine
private abbrev DecodedLateRoute := steinerUnaryLateIntervalOriginalMachine
private def decodedLateDivider : DecodedLateSymbol := steinerGraphSeedEarlyDivider
private def decodedLateQuota (threshold : ℕ) : DecodedLateWord :=
  List.replicate threshold (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]

/-- Use one original graph, the native decoded hub field, one request and its unary threshold. -/
def encodeSteinerUnaryLateIntervalDecoded {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (draws : List (Fin n × ℕ)) (threshold : ℕ) (suffix : DecodedLateWord) : DecodedLateWord :=
  encodeSteinerUnaryLateGraphDimension graph
    (encodeSteinerUnarySeedHubRanks draws (steinerUnaryOriginalLateDemand demand ++ decodedLateDivider ::
      (decodedLateQuota threshold ++ decodedLateDivider :: suffix)))

private instance : DecidableEq DecodedLateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype DecodedLateSymbol := DecodedLateRoute.Γk₀Fin
private instance : Fintype DecodedLateDimension.Λ := DecodedLateDimension.ΛFin
private instance : Fintype DecodedLateDimension.σ := DecodedLateDimension.σFin
private instance : Fintype DecodedLateSample.Λ := DecodedLateSample.ΛFin
private instance : Fintype DecodedLateSample.σ := DecodedLateSample.σFin
private instance : Fintype DecodedLateAll.Λ := DecodedLateAll.ΛFin
private instance : Fintype DecodedLateAll.σ := DecodedLateAll.σFin
private instance : Fintype DecodedLateRoute.Λ := DecodedLateRoute.ΛFin
private instance : Fintype DecodedLateRoute.σ := DecodedLateRoute.σFin

private inductive DecodedLateTransfer where
  | sampleDimension | saveDemand | reverseSample | prependSample | reverseAll | prependAll | prependDemand | prependGraph
  deriving DecidableEq

private instance : Fintype DecodedLateTransfer where
  elems := {.sampleDimension,.saveDemand,.reverseSample,.prependSample,.reverseAll,.prependAll,.prependDemand,.prependGraph}
  complete phase := by cases phase <;> decide

private inductive DecodedLateLabel where
  | dimension (state : DecodedLateDimension.Λ)
  | sample (state : DecodedLateSample.Λ)
  | all (state : DecodedLateAll.Λ)
  | route (state : DecodedLateRoute.Λ)
  | transfer (phase : DecodedLateTransfer)
  | mark (phase : DecodedLateTransfer)
  | finish
  deriving Fintype

private abbrev DecodedLateRegister := Option DecodedLateSymbol × DecodedLateDimension.σ × DecodedLateSample.σ ×
  DecodedLateAll.σ × DecodedLateRoute.σ
private abbrev DecodedLateCode := StackMachineTag.Program (Fin 54) DecodedLateSymbol DecodedLateLabel DecodedLateRegister
private def decodedLateInitial : DecodedLateRegister := (none,DecodedLateDimension.initialState,DecodedLateSample.initialState,
  DecodedLateAll.initialState,DecodedLateRoute.initialState)

private def decodedLateDimensionSlots : Fin 4 ↪ Fin 54 where
  toFun port := ⟨48+port.val,by have below := port.isLt; omega⟩
  inj' := by
    intro a b same
    have equal := congrArg Fin.val same
    apply Fin.ext
    change 48+a.val = 48+b.val at equal
    omega

private def decodedLateSampleSlots : Fin 12 ↪ Fin 54 where
  toFun port := if port = 10 then 48 else if port = 8 then 52 else Fin.castLE (by decide : 12 ≤ 54) port
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def decodedLateAllSlots : Fin 3 ↪ Fin 54 where
  toFun port := if port = 0 then 51 else if port = 1 then 53 else 1
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def decodedLateRouteSlots : Fin 54 ↪ Fin 54 := Function.Embedding.refl _

private def decodedLateDimensionTag : StackMachineTag DecodedLateSymbol DecodedLateSymbol
    DecodedLateDimension.Λ DecodedLateLabel DecodedLateDimension.σ DecodedLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .dimension
  writeRegister register := (none,register,decodedLateInitial.2.2)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedLateSampleTag : StackMachineTag DecodedLateSymbol DecodedLateSymbol
    DecodedLateSample.Λ DecodedLateLabel DecodedLateSample.σ DecodedLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .sample
  writeRegister register := (none,decodedLateInitial.2.1,register,decodedLateInitial.2.2.2)
  readRegister register := register.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedLateAllTag : StackMachineTag DecodedLateSymbol DecodedLateSymbol
    DecodedLateAll.Λ DecodedLateLabel DecodedLateAll.σ DecodedLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .all
  writeRegister register := (none,decodedLateInitial.2.1,decodedLateInitial.2.2.1,register,decodedLateInitial.2.2.2.2)
  readRegister register := register.2.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedLateRouteTag : StackMachineTag DecodedLateSymbol DecodedLateSymbol
    DecodedLateRoute.Λ DecodedLateLabel DecodedLateRoute.σ DecodedLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .route
  writeRegister register := (none,decodedLateInitial.2.1,decodedLateInitial.2.2.1,decodedLateInitial.2.2.2.1,register)
  readRegister register := register.2.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedLateMove (source destination : Fin 54) (apart : source ≠ destination) (delimiter : Option DecodedLateSymbol)
    (phase : DecodedLateTransfer) (after : DecodedLateLabel) :
    StackPrefixMove (Fin 54) DecodedLateSymbol DecodedLateLabel DecodedLateRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .transfer phase
  after := some after
  initial := decodedLateInitial
  record symbol := (symbol,decodedLateInitial.2)
  read := Prod.fst
  read_record _ := rfl

private def decodedLatePart (phase : DecodedLateTransfer) :
    StackPrefixMove (Fin 54) DecodedLateSymbol DecodedLateLabel DecodedLateRegister :=
  match phase with
  | .sampleDimension => decodedLateMove 50 48 (by decide) none phase (.sample DecodedLateSample.main)
  | .saveDemand => decodedLateMove 48 50 (by decide) (some decodedLateDivider) phase (.mark .reverseSample)
  | .reverseSample => decodedLateMove 52 51 (by decide) none phase (.transfer .prependSample)
  | .prependSample => decodedLateMove 51 48 (by decide) none phase (.mark .reverseAll)
  | .reverseAll => decodedLateMove 53 51 (by decide) none phase (.transfer .prependAll)
  | .prependAll => decodedLateMove 51 48 (by decide) none phase (.mark .prependDemand)
  | .prependDemand => decodedLateMove 50 48 (by decide) none phase (.mark .prependGraph)
  | .prependGraph => decodedLateMove 49 48 (by decide) none phase (.route DecodedLateRoute.main)

private def decodedLateProgram : DecodedLateLabel → DecodedLateCode
  | .dimension state => StackIndexEmbedding.statement decodedLateDimensionSlots
      (decodedLateDimensionTag.returningStatement (.mark .sampleDimension) (DecodedLateDimension.m state))
  | .sample state => StackIndexEmbedding.statement decodedLateSampleSlots
      (decodedLateSampleTag.returningStatement (.all DecodedLateAll.main) (DecodedLateSample.m state))
  | .all state => StackIndexEmbedding.statement decodedLateAllSlots
      (decodedLateAllTag.returningStatement (.transfer .saveDemand) (DecodedLateAll.m state))
  | .route state => StackIndexEmbedding.statement decodedLateRouteSlots
      (decodedLateRouteTag.returningStatement .finish (DecodedLateRoute.m state))
  | .transfer phase => (decodedLatePart phase).code
  | .mark phase => push 48 (fun _ => decodedLateDivider) (goto fun _ => .transfer phase)
  | .finish => halt

/-- Obtain both probes from the graph dimension and the decoded draws, then run exact native late routing. -/
abbrev steinerUnaryLateIntervalDecodedMachine : FinTM2 where
  K := Fin 54
  k₀ := 48
  k₁ := 48
  Γ _ := DecodedLateSymbol
  Λ := DecodedLateLabel
  main := .dimension DecodedLateDimension.main
  σ := DecodedLateRegister
  initialState := decodedLateInitial
  m := decodedLateProgram

private abbrev DecodedLateHost := steinerUnaryLateIntervalDecodedMachine
private abbrev DecodedLateTapes := Fin 54 → DecodedLateWord
private def decodedLateTapes (live graph demand work sample all : DecodedLateWord) : DecodedLateTapes :=
  fun port => if port=48 then live else if port=49 then graph else if port=50 then demand
    else if port=51 then work else if port=52 then sample else if port=53 then all else []

private def decodedLateCfg (label : Option DecodedLateLabel) (tapes : DecodedLateTapes) : DecodedLateHost.Cfg :=
  ⟨label,decodedLateInitial,tapes⟩
private abbrev DecodedLateRun (first last : DecodedLateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime DecodedLateHost.step first (some last) ticks

private def decodedLateOne {first last : DecodedLateHost.Cfg} (step : DecodedLateHost.step first = some last) :
    DecodedLateRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def decodedLateThen {first middle last : DecodedLateHost.Cfg} {x y : ℕ}
    (before : DecodedLateRun first middle x) (after : DecodedLateRun middle last y) : DecodedLateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem decodedLateSetLive (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 48 word = decodedLateTapes word graph demand work sample all := by
  funext port
  by_cases active : port = 48
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]
private theorem decodedLateSetGraph (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 49 word = decodedLateTapes live word demand work sample all := by
  funext port
  by_cases active : port = 49
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]
private theorem decodedLateSetDemand (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 50 word = decodedLateTapes live graph word work sample all := by
  funext port
  by_cases active : port = 50
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]
private theorem decodedLateSetWork (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 51 word = decodedLateTapes live graph demand word sample all := by
  funext port
  by_cases active : port = 51
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]
private theorem decodedLateSetSample (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 52 word = decodedLateTapes live graph demand work word all := by
  funext port
  by_cases active : port = 52
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]
private theorem decodedLateSetAll (live graph demand work sample all word : DecodedLateWord) :
    Function.update (decodedLateTapes live graph demand work sample all) 53 word = decodedLateTapes live graph demand work sample word := by
  funext port
  by_cases active : port = 53
  · subst port; rfl
  · simp only [decodedLateTapes,Function.update_apply,active,ite_false]

private theorem decodedLateSingle (word : DecodedLateWord) :
    decodedLateTapes word [] [] [] [] [] = fun port => if port=48 then word else [] := by
  funext port
  simp only [decodedLateTapes,ite_self]

private theorem decodedLateMountedTapes {K : Type} [DecidableEq K] (slot : K ↪ Fin 54)
    (inner : K → DecodedLateWord) (extra expected : DecodedLateTapes)
    (used : ∀ port, inner port = expected (slot port))
    (unused : ∀ port, (∀ i, slot i ≠ port) → extra port = expected port) :
    StackIndexEmbedding.tapesAt slot (fun port => (inner port).map id) extra = expected := by
  funext port
  by_cases embedded : ∃ i, slot i = port
  · obtain ⟨i,rfl⟩ := embedded
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,used]
  · have outside : ∀ i, slot i ≠ port := fun i eq => embedded ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,unused port outside]

private noncomputable def decodedLateReadGraph {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : DecodedLateWord) :
    let input := encodeSteinerUnaryLateGraphDimension graph suffix
    let archive := (steinerUnaryOriginalLateGraph graph).reverse
    let count := encodeSteinerUnaryAllVertexCandidates n
    DecodedLateRun (decodedLateCfg (some (.dimension DecodedLateDimension.main)) (decodedLateTapes input [] [] [] [] []))
      (decodedLateCfg (some (.mark .sampleDimension)) (decodedLateTapes suffix archive count count [] []))
      ((steinerUnaryOriginalLateGraph graph).length+1) := by
  intro input archive count
  let blank : DecodedLateTapes := fun _ => []
  let entry : DecodedLateLabel := .dimension DecodedLateDimension.main
  let next : DecodedLateLabel := .mark .sampleDimension
  let body : Fin 4 → DecodedLateWord := ![suffix,archive,count,count]
  have start := StackIndexEmbedding.mountedReturn_singleton decodedLateDimensionSlots decodedLateDimensionTag next blank
    (fun _ => rfl) rfl (initList DecodedLateDimension input) DecodedLateDimension.k₀ input entry decodedLateInitial rfl rfl fun _ => rfl
  have run := StackIndexEmbedding.mountedReturn_run decodedLateDimensionSlots decodedLateDimensionTag next blank
    (base := DecodedLateDimension.m) (host := decodedLateProgram) (fun _ => rfl) (steinerUnaryLateGraphDimensionMachine_run graph suffix)
  rw [start] at run
  have initial : Function.update blank 48 input = decodedLateTapes input [] [] [] [] [] := by
    rw [decodedLateSingle]
    exact funext (Function.update_apply blank 48 input)
  have captured : decodedLateTapes suffix archive count count [] [] =
      StackIndexEmbedding.tapesAt decodedLateDimensionSlots (fun port => (body port).map id) blank := by
    symm
    refine decodedLateMountedTapes _ _ _ _ ?_ ?_
    · intro port
      fin_cases port <;> rfl
    · intro port outside
      have noLive : port ≠ 48 := fun eq => outside 0 eq.symm
      have noGraph : port ≠ 49 := fun eq => outside 1 eq.symm
      have noCount : port ≠ 50 := fun eq => outside 2 eq.symm
      have noSpare : port ≠ 51 := fun eq => outside 3 eq.symm
      simp only [blank,decodedLateTapes,noLive,noGraph,noCount,noSpare,ite_false,ite_self]
  have final : StackIndexEmbedding.mountedReturn decodedLateDimensionSlots decodedLateDimensionTag next blank
      (⟨none,DecodedLateDimension.initialState,body⟩ : DecodedLateDimension.Cfg) =
      decodedLateCfg (some next) (decodedLateTapes suffix archive count count [] []) :=
    congrArg (TM2.Cfg.mk (some next) decodedLateInitial) captured.symm
  change EvalsToInTime DecodedLateHost.step ⟨some entry,decodedLateInitial,Function.update blank 48 input⟩
    (some (StackIndexEmbedding.mountedReturn decodedLateDimensionSlots decodedLateDimensionTag next blank
      (⟨none,DecodedLateDimension.initialState,body⟩ : DecodedLateDimension.Cfg))) _ at run
  simpa only [initial,final,decodedLateCfg] using run

private theorem decodedLatePartAgain (phase : DecodedLateTransfer) : (decodedLatePart phase).again = .transfer phase := by
  cases phase <;> rfl
private theorem decodedLatePartInitial (phase : DecodedLateTransfer) : (decodedLatePart phase).initial = decodedLateInitial := by
  cases phase <;> rfl
private theorem decodedLatePartInsert (phase : DecodedLateTransfer) : (decodedLatePart phase).insert = [] := by
  cases phase <;> rfl

private def decodedLateMoveAll (phase : DecodedLateTransfer) (word : DecodedLateWord) (tapes : DecodedLateTapes)
    (whole : (decodedLatePart phase).delimiter = none) (shape : tapes (decodedLatePart phase).source = word) :
    let part := decodedLatePart phase
    DecodedLateRun (decodedLateCfg (some (.transfer phase)) tapes)
      (decodedLateCfg part.after (Function.update (Function.update tapes part.destination
        (word.reverse++tapes part.destination)) part.source [])) (word.length+1) := by
  intro part
  have on : decodedLateProgram part.again = part.code := by rw [decodedLatePartAgain]; rfl
  have run := part.runAll (host := decodedLateProgram) on word tapes shape whole
  simpa only [part,decodedLatePartAgain,decodedLatePartInitial,decodedLatePartInsert,StackPrefixMove.afterTapes,
    List.nil_append,List.tail_nil,decodedLateCfg,DecodedLateRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalDecodedMachine] using run

private def decodedLateMarkRun (phase : DecodedLateTransfer) (live graph demand work sample all : DecodedLateWord) :
    DecodedLateRun (decodedLateCfg (some (.mark phase)) (decodedLateTapes live graph demand work sample all))
      (decodedLateCfg (some (.transfer phase)) (decodedLateTapes (decodedLateDivider::live) graph demand work sample all)) 1 := by
  apply decodedLateOne
  change some (decodedLateCfg (some (.transfer phase))
    (Function.update (decodedLateTapes live graph demand work sample all) 48 (decodedLateDivider::live))) = _
  rw [decodedLateSetLive]

private theorem decodedLateCountLength (n : ℕ) : (encodeSteinerUnaryAllVertexCandidates n).length = n := by
  change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length = n
  exact List.length_replicate

private def decodedLateLoadDimension (n : ℕ) (graph hub : DecodedLateWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    DecodedLateRun (decodedLateCfg (some (.mark .sampleDimension)) (decodedLateTapes hub graph count count [] []))
      (decodedLateCfg (some (.sample DecodedLateSample.main))
        (decodedLateTapes (count++decodedLateDivider::hub) graph [] count [] [])) (n+2) := by
  intro count
  let marked := decodedLateTapes (decodedLateDivider::hub) graph count count [] []
  have mark := decodedLateMarkRun .sampleDimension hub graph count count [] []
  have load := decodedLateMoveAll .sampleDimension count marked rfl rfl
  change DecodedLateRun (decodedLateCfg (some (.transfer .sampleDimension)) marked)
    (decodedLateCfg (some (.sample DecodedLateSample.main))
      (Function.update (Function.update marked 48 (count.reverse++decodedLateDivider::hub)) 50 [])) _ at load
  have same : count.reverse = count := by
    change (List.replicate n (steinerGraphSeedWordSymbol (some true))).reverse = _
    exact List.reverse_replicate
  simp only [marked,decodedLateSetLive,decodedLateSetDemand,same,show count.length=n from decodedLateCountLength n] at load
  simpa only [show 1+(n+1) = n+2 by omega] using decodedLateThen mark load

private noncomputable def decodedLateMakeSample {n : ℕ} (draws : List (Fin n × ℕ)) (graph tail : DecodedLateWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    let input := encodeSteinerUnarySeedHubPreparation draws tail
    let probes := encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws)
    let inspected := (encodeSteinerUnarySeedHubPreparation draws []).length
    DecodedLateRun (decodedLateCfg (some (.sample DecodedLateSample.main)) (decodedLateTapes input graph [] count [] []))
      (decodedLateCfg (some (.all DecodedLateAll.main)) (decodedLateTapes tail graph [] count probes []))
      (steinerUnarySeedHubPreparationClock.eval inspected) := by
  intro count input probes inspected
  let extra := decodedLateTapes [] graph [] count [] []
  let body : Fin 12 → DecodedLateWord := fun port => if port=10 then tail else if port=8 then probes else []
  let next : DecodedLateLabel := .all DecodedLateAll.main
  have clean (port : Fin 12) : extra (decodedLateSampleSlots port) = [] := by fin_cases port <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton decodedLateSampleSlots decodedLateSampleTag next extra clean rfl
    (initList DecodedLateSample input) DecodedLateSample.k₀ input (.sample DecodedLateSample.main)
    decodedLateInitial rfl rfl (fun _ => rfl)
  have child : EvalsToInTime DecodedLateSample.step (initList DecodedLateSample input)
      (some ⟨none,DecodedLateSample.initialState,body⟩) (steinerUnarySeedHubPreparationClock.eval inspected) := by
    convert steinerUnarySeedHubPreparationMachine_run draws tail using 2
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none DecodedLateSample.initialState)
    funext port
    fin_cases port <;> rfl
  have run := StackIndexEmbedding.mountedReturn_run decodedLateSampleSlots decodedLateSampleTag next extra
    (base := DecodedLateSample.m) (host := decodedLateProgram) (fun _ => rfl) child
  rw [start] at run
  have mapped : StackIndexEmbedding.tapesAt decodedLateSampleSlots (fun port => (body port).map id) extra =
      decodedLateTapes tail graph [] count probes [] := by
    refine decodedLateMountedTapes _ _ _ _ ?_ ?_
    · intro port
      fin_cases port <;> rfl
    · intro port outside
      have noInput : port ≠ 48 := fun eq => outside 10 eq.symm
      have noProbes : port ≠ 52 := fun eq => outside 8 eq.symm
      simp only [extra,decodedLateTapes,noInput,noProbes,ite_false]
  have final : StackIndexEmbedding.mountedReturn decodedLateSampleSlots decodedLateSampleTag next extra
      (⟨none,DecodedLateSample.initialState,body⟩ : DecodedLateSample.Cfg) =
      decodedLateCfg (some next) (decodedLateTapes tail graph [] count probes []) :=
    congrArg (TM2.Cfg.mk (some next) decodedLateInitial) mapped
  change DecodedLateRun (decodedLateCfg (some (.sample DecodedLateSample.main)) (Function.update extra 48 input))
    (StackIndexEmbedding.mountedReturn decodedLateSampleSlots decodedLateSampleTag next extra
      (⟨none,DecodedLateSample.initialState,body⟩ : DecodedLateSample.Cfg)) _ at run
  rw [final] at run
  simpa only [extra,decodedLateSetLive] using run

private noncomputable def decodedLateMakeAll (n : ℕ) (graph tail sample : DecodedLateWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    DecodedLateRun (decodedLateCfg (some (.all DecodedLateAll.main)) (decodedLateTapes tail graph [] count sample []))
      (decodedLateCfg (some (.transfer .saveDemand)) (decodedLateTapes tail graph [] [] sample probes)) (5*n^2+2*n+3) := by
  intro count probes
  let extra := decodedLateTapes tail graph [] [] sample []
  let next : DecodedLateLabel := .transfer .saveDemand
  have clear (port : Fin 3) : extra (decodedLateAllSlots port) = [] := by fin_cases port <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton decodedLateAllSlots decodedLateAllTag next extra clear rfl
    (initList DecodedLateAll count) DecodedLateAll.k₀ count (.all DecodedLateAll.main) decodedLateInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton decodedLateAllSlots decodedLateAllTag next extra clear rfl
    (haltList DecodedLateAll probes) DecodedLateAll.k₁ probes next decodedLateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedLateAllSlots decodedLateAllTag next extra
    (base := DecodedLateAll.m) (host := decodedLateProgram) (fun _ => rfl) (steinerUnaryAllVertexCandidatesMachine_run n)
  rw [start,stop] at run
  change DecodedLateRun (decodedLateCfg (some (.all DecodedLateAll.main)) (Function.update extra 51 count))
    (decodedLateCfg (some next) (Function.update extra 53 probes)) _ at run
  simpa only [extra,decodedLateSetWork,decodedLateSetAll] using run

private theorem decodedLateQuotaSafe (value : ℕ) : decodedLateDivider ∉ decodedLateQuota value := by
  intro member
  rcases List.mem_append.mp member with tally | ending
  · have equal := List.eq_of_mem_replicate tally
    cases equal
  · have equal := List.mem_singleton.mp ending
    cases equal

private theorem decodedLateDemandSafe {n : ℕ} (demand : Fin n × Fin n) :
    decodedLateDivider ∉ steinerUnaryOriginalLateDemand demand := by
  change decodedLateDivider ∉ decodedLateQuota demand.1.val ++ decodedLateQuota demand.2.val
  intro member
  rcases List.mem_append.mp member with first | second
  · exact decodedLateQuotaSafe demand.1.val first
  · exact decodedLateQuotaSafe demand.2.val second

private def decodedLateSaveDemand (demand graph sample all remaining : DecodedLateWord) (safe : decodedLateDivider ∉ demand) :
    DecodedLateRun (decodedLateCfg (some (.transfer .saveDemand))
      (decodedLateTapes (demand++decodedLateDivider::remaining) graph [] [] sample all))
      (decodedLateCfg (some (.mark .reverseSample)) (decodedLateTapes remaining graph demand.reverse [] sample all))
      (demand.length+1) := by
  let tapes := decodedLateTapes (demand++decodedLateDivider::remaining) graph [] [] sample all
  let part := decodedLatePart .saveDemand
  have allowed (symbol : DecodedLateSymbol) (inside : symbol ∈ demand) : part.accept (some symbol) = true := by
    change decide (some symbol ≠ some decodedLateDivider) = true
    exact decide_eq_true (fun equal => safe (Option.some.inj equal ▸ inside))
  have run := part.run (host := decodedLateProgram) rfl demand (decodedLateDivider::remaining) tapes rfl allowed rfl
  change DecodedLateRun (decodedLateCfg (some (.transfer .saveDemand)) tapes)
    (decodedLateCfg (some (.mark .reverseSample)) (Function.update (Function.update tapes 50 (demand.reverse++[])) 48 remaining)) _ at run
  simpa only [tapes,decodedLateSetDemand,decodedLateSetLive,List.append_nil] using run

private def decodedLatePrependProbes (selectSample : Bool) (live graph demand sample all : DecodedLateWord) :
    let probes := if selectSample then sample else all
    let scan := if selectSample then DecodedLateTransfer.reverseSample else .reverseAll
    let next := if selectSample then DecodedLateTransfer.reverseAll else .prependDemand
    DecodedLateRun (decodedLateCfg (some (.mark scan)) (decodedLateTapes live graph demand [] sample all))
      (decodedLateCfg (some (.mark next)) (decodedLateTapes (probes++decodedLateDivider::live)
        graph demand [] (if selectSample then [] else sample) (if selectSample then all else []))) (2*probes.length+3) := by
  intro probes scan next
  let release := if selectSample then DecodedLateTransfer.prependSample else .prependAll
  let markedWord := decodedLateDivider :: live
  let marked := decodedLateTapes markedWord graph demand [] sample all
  let remainingSample := if selectSample then [] else sample
  let remainingAll := if selectSample then all else []
  let reversed := decodedLateTapes markedWord graph demand probes.reverse remainingSample remainingAll
  have mark := decodedLateMarkRun scan live graph demand [] sample all
  have source : marked (decodedLatePart scan).source = probes := by cases selectSample <;> rfl
  have endOfTape : (decodedLatePart scan).delimiter = none := by cases selectSample <;> rfl
  have reverse := decodedLateMoveAll scan probes marked endOfTape source
  have reverseShape :
      (let part := decodedLatePart scan
       DecodedLateRun (decodedLateCfg (some (.transfer scan)) marked)
         (decodedLateCfg part.after (Function.update (Function.update marked part.destination
           (probes.reverse ++ marked part.destination)) part.source [])) (probes.length+1)) →
        DecodedLateRun (decodedLateCfg (some (.transfer scan)) marked)
          (decodedLateCfg (some (.transfer release)) reversed) (probes.length+1) := by
    intro run
    cases selectSample
    · change DecodedLateRun (decodedLateCfg (some (.transfer .reverseAll)) marked)
        (decodedLateCfg (some (.transfer .prependAll)) (Function.update (Function.update marked 51 (probes.reverse++[])) 53 [])) _ at run
      simpa [scan,release,marked,reversed,remainingSample,remainingAll,decodedLateSetWork,decodedLateSetAll] using run
    · change DecodedLateRun (decodedLateCfg (some (.transfer .reverseSample)) marked)
        (decodedLateCfg (some (.transfer .prependSample)) (Function.update (Function.update marked 51 (probes.reverse++[])) 52 [])) _ at run
      simpa [scan,release,marked,reversed,remainingSample,remainingAll,decodedLateSetWork,decodedLateSetSample] using run
  have releaseSource : reversed (decodedLatePart release).source = probes.reverse := by cases selectSample <;> rfl
  have releaseEnd : (decodedLatePart release).delimiter = none := by cases selectSample <;> rfl
  have prepend := decodedLateMoveAll release probes.reverse reversed releaseEnd releaseSource
  have prependShape :
      (let part := decodedLatePart release
       DecodedLateRun (decodedLateCfg (some (.transfer release)) reversed)
         (decodedLateCfg part.after (Function.update (Function.update reversed part.destination
           (probes.reverse.reverse++reversed part.destination)) part.source [])) (probes.reverse.length+1)) →
        DecodedLateRun (decodedLateCfg (some (.transfer release)) reversed)
          (decodedLateCfg (some (.mark next)) (decodedLateTapes (probes++markedWord) graph demand [] remainingSample remainingAll))
          (probes.length+1) := by
    intro run
    cases selectSample <;>
      (change DecodedLateRun (decodedLateCfg (some (.transfer release)) reversed)
        (decodedLateCfg (some (.mark next)) (Function.update (Function.update reversed 48 (probes.reverse.reverse++markedWord)) 51 [])) _ at run
       simpa only [reversed,decodedLateSetLive,decodedLateSetWork,List.reverse_reverse,List.length_reverse] using run)
  have run := decodedLateThen (decodedLateThen mark (reverseShape reverse)) (prependShape prepend)
  convert run using 1
  omega

private def decodedLateAssemble (graph demand sample all remaining : DecodedLateWord) :
    let whole := graph ++ decodedLateDivider :: (demand ++ decodedLateDivider ::
      (all ++ decodedLateDivider :: (sample ++ decodedLateDivider :: remaining)))
    DecodedLateRun (decodedLateCfg (some (.mark .reverseSample))
      (decodedLateTapes remaining graph.reverse demand.reverse [] sample all))
      (decodedLateCfg (some (.route DecodedLateRoute.main)) (decodedLateTapes whole [] [] [] [] []))
      (2*sample.length+2*all.length+demand.length+graph.length+10) := by
  intro whole
  let withSample := sample ++ decodedLateDivider :: remaining
  let withAll := all ++ decodedLateDivider :: withSample
  let withDemand := demand ++ decodedLateDivider :: withAll
  let markedDemand := decodedLateTapes (decodedLateDivider::withAll) graph.reverse demand.reverse [] [] []
  let markedGraph := decodedLateTapes (decodedLateDivider::withDemand) graph.reverse [] [] [] []
  have sampled := decodedLatePrependProbes true remaining graph.reverse demand.reverse sample all
  have entire := decodedLatePrependProbes false withSample graph.reverse demand.reverse [] all
  have markDemand := decodedLateMarkRun .prependDemand withAll graph.reverse demand.reverse [] [] []
  have prependDemand := decodedLateMoveAll .prependDemand demand.reverse markedDemand rfl rfl
  change DecodedLateRun (decodedLateCfg (some (.transfer .prependDemand)) markedDemand)
    (decodedLateCfg (some (.mark .prependGraph)) (Function.update (Function.update markedDemand 48
      (demand.reverse.reverse ++ decodedLateDivider::withAll)) 50 [])) _ at prependDemand
  simp only [markedDemand,decodedLateSetLive,decodedLateSetDemand,List.reverse_reverse,List.length_reverse] at prependDemand
  have markGraph := decodedLateMarkRun .prependGraph withDemand graph.reverse [] [] [] []
  have prependGraph := decodedLateMoveAll .prependGraph graph.reverse markedGraph rfl rfl
  change DecodedLateRun (decodedLateCfg (some (.transfer .prependGraph)) markedGraph)
    (decodedLateCfg (some (.route DecodedLateRoute.main)) (Function.update (Function.update markedGraph 48
      (graph.reverse.reverse ++ decodedLateDivider::withDemand)) 49 [])) _ at prependGraph
  simp only [markedGraph,decodedLateSetLive,decodedLateSetGraph,List.reverse_reverse,List.length_reverse] at prependGraph
  have run := decodedLateThen (decodedLateThen (decodedLateThen (decodedLateThen (decodedLateThen
    sampled entire) markDemand) prependDemand) markGraph) prependGraph
  have clock : 2*sample.length+3+(2*all.length+3)+1+(demand.length+1)+1+(graph.length+1) =
      2*sample.length+2*all.length+demand.length+graph.length+10 := by omega
  change DecodedLateRun _ _ (2*sample.length+3+(2*all.length+3)+1+(demand.length+1)+1+(graph.length+1)) at run
  rw [clock] at run
  exact run

set_option maxHeartbeats 1000000 in
private noncomputable def decodedLateClassify {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (sample : List (Fin n)) (ordered : sample.Pairwise (· ≤ ·)) (threshold : ℕ) (suffix : DecodedLateWord) :
    let input := encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold suffix
    let graphArchive := (steinerUnaryOriginalLateGraph graph).reverse
    let demandArchive := (steinerUnaryOriginalLateDemand demand).reverse
    let route := steinerLateIntervalRoute threshold (reachInterval graph.toFinset demand).card (hitHub graph.toFinset sample.toFinset demand)
    let output := steinerUnaryLateIntervalRouteReply route suffix
    let inspected := (encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold []).length
    DecodedLateRun (decodedLateCfg (some (.route DecodedLateRoute.main)) (decodedLateTapes input [] [] [] [] []))
      (decodedLateCfg (some .finish) (decodedLateTapes output graphArchive demandArchive [] [] []))
      (steinerUnaryLateIntervalOriginalClock.eval inspected) := by
  intro input graphArchive demandArchive route output inspected
  let extra : DecodedLateTapes := fun _ => []
  let body := decodedLateTapes output graphArchive demandArchive [] [] []
  have child : EvalsToInTime DecodedLateRoute.step (initList DecodedLateRoute input)
      (some ⟨none,DecodedLateRoute.initialState,body⟩) (steinerUnaryLateIntervalOriginalClock.eval inspected) := by
    convert steinerUnaryLateIntervalOriginalMachine_run graph demand sample ordered threshold suffix using 2
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none DecodedLateRoute.initialState)
    funext port
    fin_cases port <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton decodedLateRouteSlots decodedLateRouteTag .finish extra
    (fun _ => rfl) rfl (initList DecodedLateRoute input) DecodedLateRoute.k₀ input (.route DecodedLateRoute.main)
    decodedLateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedLateRouteSlots decodedLateRouteTag .finish extra
    (base := DecodedLateRoute.m) (host := decodedLateProgram) (fun _ => rfl) child
  rw [start] at run
  have inputTapes : Function.update extra 48 input = decodedLateTapes input [] [] [] [] [] := by
    rw [decodedLateSingle]
    exact funext (Function.update_apply extra 48 input)
  have outputTapes : StackIndexEmbedding.tapesAt decodedLateRouteSlots (fun port => (body port).map id) extra = body :=
    decodedLateMountedTapes decodedLateRouteSlots body extra body (fun _ => rfl) (fun port off => False.elim (off port rfl))
  have final : StackIndexEmbedding.mountedReturn decodedLateRouteSlots decodedLateRouteTag .finish extra
      (⟨none,DecodedLateRoute.initialState,body⟩ : DecodedLateRoute.Cfg) = decodedLateCfg (some .finish) body :=
    congrArg (TM2.Cfg.mk (some DecodedLateLabel.finish) decodedLateInitial) outputTapes
  change DecodedLateRun (decodedLateCfg (some (.route DecodedLateRoute.main)) (Function.update extra 48 input))
    (StackIndexEmbedding.mountedReturn decodedLateRouteSlots decodedLateRouteTag .finish extra
      (⟨none,DecodedLateRoute.initialState,body⟩ : DecodedLateRoute.Cfg)) _ at run
  rw [inputTapes,final] at run
  exact run

private theorem decodedLateAllSize (n : ℕ) :
    (encodeSteinerUnaryIntervalVertexSummary (List.finRange n)).length ≤ 2*n^2 := by
  rw [← steinerUnaryVertexRankCandidates_range,steinerUnaryVertexRankCandidates_length]
  exact Nat.mul_le_mul_left 2 (encodeSteinerUnaryVertexRanks_range_length_le n)

private theorem decodedLateSampleSize {n : ℕ} (draws : List (Fin n × ℕ)) :
    (encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws)).length ≤
      (encodeSteinerUnaryIntervalVertexSummary (List.finRange n)).length := by
  have subset : List.Sublist (steinerSortedSeedHubDraws draws) (List.finRange n) := List.filter_sublist
  rw [← steinerUnaryVertexRankCandidates_vertices,← steinerUnaryVertexRankCandidates_vertices]
  exact ((subset.map Fin.val).flatMap _).length_le

private theorem decodedLateEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound both native probe builders, framing, and the one-graph routing procedure. -/
noncomputable def steinerUnaryLateIntervalDecodedClock : Polynomial ℕ :=
  steinerUnarySeedHubPreparationClock + steinerUnaryLateIntervalOriginalClock.comp
    (Polynomial.C 4 * Polynomial.X^2 + Polynomial.X + Polynomial.C 1) +
    Polynomial.C 13 * Polynomial.X^2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 18

set_option maxHeartbeats 2000000 in
/-- Route the request against the set of accepted decoder draws without preparing either probe list in advance. -/
noncomputable def steinerUnaryLateIntervalDecodedMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (draws : List (Fin n × ℕ)) (threshold : ℕ) (suffix : DecodedLateWord) :
    let input := encodeSteinerUnaryLateIntervalDecoded graph demand draws threshold suffix
    let graphWord := steinerUnaryOriginalLateGraph graph
    let demandWord := steinerUnaryOriginalLateDemand demand
    let route := steinerLateIntervalRoute threshold (reachInterval graph.toFinset demand).card
      (hitHub graph.toFinset (draws.map Prod.fst).toFinset demand)
    let output := steinerUnaryLateIntervalRouteReply route suffix
    let size := (encodeSteinerUnaryLateIntervalDecoded graph demand draws threshold []).length
    EvalsToInTime steinerUnaryLateIntervalDecodedMachine.step (initList steinerUnaryLateIntervalDecodedMachine input)
      (some ⟨none,decodedLateInitial,decodedLateTapes output graphWord.reverse demandWord.reverse [] [] []⟩)
      (steinerUnaryLateIntervalDecodedClock.eval size) := by
  intro input graphWord demandWord route output size
  let quota := decodedLateQuota threshold
  let rest := quota ++ decodedLateDivider :: suffix
  let request := demandWord ++ decodedLateDivider :: rest
  let hub := encodeSteinerUnarySeedHubRanks draws request
  let sample := steinerSortedSeedHubDraws draws
  let sampleWord := encodeSteinerUnaryIntervalVertexSummary sample
  let allWord := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let prepared := encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold suffix
  let hubSize := (encodeSteinerUnarySeedHubPreparation draws []).length
  let routeSize := (encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold []).length
  let hubBody := (encodeSteinerSeedIndexUnaryField draws).length
  have read := decodedLateReadGraph graph hub
  have dimension := decodedLateLoadDimension n graphWord.reverse hub
  have sampled := decodedLateMakeSample draws graphWord.reverse request
  have whole := decodedLateMakeAll n graphWord.reverse request sampleWord
  have save := decodedLateSaveDemand demandWord graphWord.reverse sampleWord allWord rest (decodedLateDemandSafe demand)
  have assemble := decodedLateAssemble graphWord demandWord sampleWord allWord rest
  change DecodedLateRun (decodedLateCfg (some (.mark .reverseSample))
      (decodedLateTapes rest graphWord.reverse demandWord.reverse [] sampleWord allWord))
    (decodedLateCfg (some (.route DecodedLateRoute.main)) (decodedLateTapes prepared [] [] [] [] [])) _ at assemble
  have useRoute := decodedLateClassify graph demand sample (steinerSortedSeedHubDraws_ordered draws) threshold suffix
  have hitSet : sample.toFinset = (draws.map Prod.fst).toFinset := steinerSortedSeedHubDraws_toFinset draws
  rw [hitSet] at useRoute
  have stop : DecodedLateRun (decodedLateCfg (some .finish) (decodedLateTapes output graphWord.reverse demandWord.reverse [] [] []))
      (decodedLateCfg none (decodedLateTapes output graphWord.reverse demandWord.reverse [] [] [])) 1 := decodedLateOne rfl
  have run := decodedLateThen (decodedLateThen (decodedLateThen (decodedLateThen (decodedLateThen (decodedLateThen
    (decodedLateThen read dimension) sampled) whole) save) assemble) useRoute) stop
  change DecodedLateRun (decodedLateCfg (some (.dimension DecodedLateDimension.main)) (decodedLateTapes input [] [] [] [] []))
    (decodedLateCfg none (decodedLateTapes output graphWord.reverse demandWord.reverse [] [] []))
    (graphWord.length+1+(n+2)+steinerUnarySeedHubPreparationClock.eval hubSize+(5*n^2+2*n+3)+
      (demandWord.length+1)+(2*sampleWord.length+2*allWord.length+demandWord.length+graphWord.length+10)+
      steinerUnaryLateIntervalOriginalClock.eval routeSize+1) at run
  have entry : decodedLateCfg (some (.dimension DecodedLateDimension.main)) (decodedLateTapes input [] [] [] [] []) =
      initList DecodedLateHost input := congrArg (TM2.Cfg.mk (some (DecodedLateLabel.dimension DecodedLateDimension.main))
        decodedLateInitial) (decodedLateSingle input)
  rw [entry] at run
  have rawSize : size = graphWord.length+hubBody+demandWord.length+quota.length+4 := by
    simp only [size,encodeSteinerUnaryLateIntervalDecoded,encodeSteinerUnaryLateGraphDimension,encodeSteinerUnarySeedHubRanks,
      graphWord,demandWord,quota,hubBody,List.length_append,List.length_cons,List.length_nil]
    omega
  have hubLength : hubSize = n+hubBody+2 := by
    simp only [hubSize,encodeSteinerUnarySeedHubPreparation,decodedLateCountLength,encodeSteinerUnarySeedHubRanks,hubBody,
      List.length_append,List.length_cons,List.length_nil]
    omega
  have graphWide : n ≤ graphWord.length := by
    simp only [graphWord,steinerUnaryOriginalLateGraph_dimension_and_rows,List.length_append,List.length_cons,decodedLateCountLength]
    omega
  have typedRoute : routeSize = graphWord.length+demandWord.length+allWord.length+sampleWord.length+quota.length+5 := by
    change (graphWord ++ decodedLateDivider :: (demandWord ++ decodedLateDivider :: (allWord ++ decodedLateDivider ::
      (sampleWord ++ decodedLateDivider :: (quota ++ [decodedLateDivider]))))).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have allFit : allWord.length ≤ 2*n^2 := decodedLateAllSize n
  have sampleFit : sampleWord.length ≤ allWord.length := decodedLateSampleSize draws
  have dimensionFit : n^2 ≤ size^2 := Nat.pow_le_pow_left (by omega) _
  have hubTime : steinerUnarySeedHubPreparationClock.eval hubSize ≤ steinerUnarySeedHubPreparationClock.eval size :=
    decodedLateEvalMono _ (show hubSize ≤ size by omega)
  have routeTime : steinerUnaryLateIntervalOriginalClock.eval routeSize ≤ steinerUnaryLateIntervalOriginalClock.eval (4*size^2+size+1) :=
    decodedLateEvalMono _ (show routeSize ≤ 4*size^2+size+1 by omega)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateIntervalDecodedClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  omega

end OnlineReachabilityPreservers
