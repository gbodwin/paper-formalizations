import OnlineReachabilityPreservers.SteinerUnaryLateIntervalQueryMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Frame both late interval queries from one original graph and request. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalLateSymbol := SteinerGraphSeedStartSymbol
private abbrev OriginalLateWord := List OriginalLateSymbol
private abbrev OriginalLateQuery := steinerUnaryLateIntervalQueryMachine
private def originalLateDivider : OriginalLateSymbol := steinerGraphSeedEarlyDivider
private def originalLateBoundary : OriginalLateSymbol := .inl ()
private def originalLateField (value : ℕ) : OriginalLateWord :=
  List.replicate value (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]

/-- The original directed graph word used by both native reachability searches. -/
def steinerUnaryOriginalLateGraph {n : ℕ} (graph : List (Fin n × Fin n)) : OriginalLateWord :=
  (encodeSteinerUnaryGraphHopCodes graph).map (Sum.inr ∘ Sum.inr)

/-- The two original unary demand keys, in order. -/
def steinerUnaryOriginalLateDemand {n : ℕ} (demand : Fin n × Fin n) : OriginalLateWord :=
  originalLateField demand.1.val ++ originalLateField demand.2.val

/-- Supply the original graph and demand once, followed by both probe lists and the threshold. -/
def encodeSteinerUnaryLateIntervalOriginal {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (sample : List (Fin n)) (threshold : ℕ) (suffix : OriginalLateWord) : OriginalLateWord :=
  steinerUnaryOriginalLateGraph graph ++ originalLateDivider ::
    (steinerUnaryOriginalLateDemand demand ++ originalLateDivider ::
      (encodeSteinerUnaryIntervalVertexSummary (List.finRange n) ++ originalLateDivider ::
        (encodeSteinerUnaryIntervalVertexSummary sample ++ originalLateDivider ::
          (originalLateField threshold ++ originalLateDivider :: suffix))))

private instance : DecidableEq OriginalLateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalLateSymbol := OriginalLateQuery.Γk₀Fin
private instance : Fintype OriginalLateQuery.Λ := OriginalLateQuery.ΛFin
private instance : Fintype OriginalLateQuery.σ := OriginalLateQuery.σFin

private inductive OriginalLateField where
  | graph | demand | allProbes | sampledProbes
  deriving DecidableEq

private instance : Fintype OriginalLateField where
  elems := {.graph,.demand,.allProbes,.sampledProbes}
  complete field := by cases field <;> decide

private inductive OriginalLateLabel where
  | save (field : OriginalLateField)
  | divider (all : Bool)
  | copyGraph (all : Bool)
  | restoreGraph (all : Bool)
  | markProbes (all : Bool)
  | prependProbes (all : Bool)
  | copyDemand (all : Bool)
  | restoreDemand (all : Bool)
  | query (state : OriginalLateQuery.Λ)
  | finish
  deriving Fintype

private abbrev OriginalLateRegister := Option OriginalLateSymbol × OriginalLateQuery.σ
private abbrev OriginalLateCode := StackMachineTag.Program (Fin 54) OriginalLateSymbol OriginalLateLabel OriginalLateRegister
private def originalLateInitial : OriginalLateRegister := (none,OriginalLateQuery.initialState)
private def originalLateRecord (symbol : Option OriginalLateSymbol) : OriginalLateRegister := (symbol,OriginalLateQuery.initialState)
private def originalLateSlots : Fin 49 ↪ Fin 54 := Fin.castLEEmb (by decide)

private def originalLateTag : StackMachineTag OriginalLateSymbol OriginalLateSymbol
    OriginalLateQuery.Λ OriginalLateLabel OriginalLateQuery.σ OriginalLateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .query
  writeRegister state := (none,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalLateFieldSlot : OriginalLateField → Fin 54
  | .graph => 49
  | .demand => 50
  | .allProbes => 51
  | .sampledProbes => 52

private def originalLateAfterField : OriginalLateField → OriginalLateLabel
  | .graph => .save .demand
  | .demand => .save .allProbes
  | .allProbes => .save .sampledProbes
  | .sampledProbes => .divider false

private def originalLateSave (field : OriginalLateField) :
    StackPrefixMove (Fin 54) OriginalLateSymbol OriginalLateLabel OriginalLateRegister where
  source := 48
  destination := originalLateFieldSlot field
  apart := by cases field <;> decide
  delimiter := some originalLateDivider
  insert := []
  again := .save field
  after := some (originalLateAfterField field)
  initial := originalLateInitial
  record := originalLateRecord
  read := Prod.fst
  read_record _ := rfl

private def originalLatePrependProbes (all : Bool) :
    StackPrefixMove (Fin 54) OriginalLateSymbol OriginalLateLabel OriginalLateRegister where
  source := if all then 51 else 52
  destination := 48
  apart := by cases all <;> decide
  delimiter := none
  insert := []
  again := .prependProbes all
  after := some (.copyDemand all)
  initial := originalLateInitial
  record := originalLateRecord
  read := Prod.fst
  read_record _ := rfl

private def originalLateCopy (graph all : Bool) : StackWordCopy (Fin 54) OriginalLateSymbol OriginalLateLabel OriginalLateRegister where
  source := if graph then 49 else 50
  scratch := 53
  destination := 48
  source_scratch := by cases graph <;> decide
  source_destination := by cases graph <;> decide
  scratch_destination := by decide
  scan := if graph then .copyGraph all else .copyDemand all
  restore := if graph then .restoreGraph all else .restoreDemand all
  after := some (if graph then .markProbes all else if all then .query OriginalLateQuery.main else .divider true)
  initial := originalLateInitial
  record := originalLateRecord
  read := Prod.fst
  read_record _ := rfl

private def originalLateProgram : OriginalLateLabel → OriginalLateCode
  | .save field => (originalLateSave field).code
  | .divider all => push 48 (fun _ => originalLateDivider) (goto fun _ => .copyGraph all)
  | .copyGraph all => (originalLateCopy true all).scanCode
  | .restoreGraph all => (originalLateCopy true all).restorePart.code
  | .markProbes all => push 48 (fun _ => originalLateBoundary) (goto fun _ => .prependProbes all)
  | .prependProbes all => (originalLatePrependProbes all).code
  | .copyDemand all => (originalLateCopy false all).scanCode
  | .restoreDemand all => (originalLateCopy false all).restorePart.code
  | .query state => StackIndexEmbedding.statement originalLateSlots
      (originalLateTag.returningStatement .finish (OriginalLateQuery.m state))
  | .finish => halt

/-- Run the native pair of interval queries while retaining the original graph and demand on separate tapes. -/
abbrev steinerUnaryLateIntervalOriginalMachine : FinTM2 where
  K := Fin 54
  k₀ := 48
  k₁ := 48
  Γ _ := OriginalLateSymbol
  Λ := OriginalLateLabel
  main := .save .graph
  σ := OriginalLateRegister
  initialState := originalLateInitial
  m := originalLateProgram

private abbrev OriginalLateHost := steinerUnaryLateIntervalOriginalMachine
private abbrev OriginalLateTapes := Fin 54 → OriginalLateWord
private def originalLateTapes (live graph demand all sample : OriginalLateWord) : OriginalLateTapes :=
  fun port => if port=48 then live else if port=49 then graph else if port=50 then demand
    else if port=51 then all else if port=52 then sample else []

private def originalLateCfg (label : Option OriginalLateLabel) (tapes : OriginalLateTapes) : OriginalLateHost.Cfg :=
  ⟨label,originalLateInitial,tapes⟩
private abbrev OriginalLateRun (first last : OriginalLateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalLateHost.step first (some last) ticks

private def originalLateOne {first last : OriginalLateHost.Cfg} (step : OriginalLateHost.step first = some last) :
    OriginalLateRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def originalLateThen {first middle last : OriginalLateHost.Cfg} {x y : ℕ}
    (before : OriginalLateRun first middle x) (after : OriginalLateRun middle last y) : OriginalLateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalLateSetLive (live graph demand all sample word : OriginalLateWord) :
    Function.update (originalLateTapes live graph demand all sample) 48 word = originalLateTapes word graph demand all sample := by
  funext port
  by_cases active : port = 48
  · subst port; rfl
  · simp only [originalLateTapes,Function.update_apply,active,ite_false]

private theorem originalLateSetGraph (live graph demand all sample word : OriginalLateWord) :
    Function.update (originalLateTapes live graph demand all sample) 49 word = originalLateTapes live word demand all sample := by
  funext port
  by_cases active : port = 49
  · subst port; rfl
  · simp only [originalLateTapes,Function.update_apply,active,ite_false]

private theorem originalLateSetDemand (live graph demand all sample word : OriginalLateWord) :
    Function.update (originalLateTapes live graph demand all sample) 50 word = originalLateTapes live graph word all sample := by
  funext port
  by_cases active : port = 50
  · subst port; rfl
  · simp only [originalLateTapes,Function.update_apply,active,ite_false]

private theorem originalLateSetAll (live graph demand all sample word : OriginalLateWord) :
    Function.update (originalLateTapes live graph demand all sample) 51 word = originalLateTapes live graph demand word sample := by
  funext port
  by_cases active : port = 51
  · subst port; rfl
  · simp only [originalLateTapes,Function.update_apply,active,ite_false]

private theorem originalLateSetSample (live graph demand all sample word : OriginalLateWord) :
    Function.update (originalLateTapes live graph demand all sample) 52 word = originalLateTapes live graph demand all word := by
  funext port
  by_cases active : port = 52
  · subst port; rfl
  · simp only [originalLateTapes,Function.update_apply,active,ite_false]

private def originalLateSaveRun (field : OriginalLateField) (word rest : OriginalLateWord) (tapes : OriginalLateTapes)
    (shape : tapes 48 = word ++ originalLateDivider :: rest) (safe : originalLateDivider ∉ word) :
    let slot := originalLateFieldSlot field
    OriginalLateRun (originalLateCfg (some (.save field)) tapes)
      (originalLateCfg (some (originalLateAfterField field)) (Function.update
        (Function.update tapes slot (word.reverse ++ tapes slot)) 48 rest)) (word.length+1) := by
  intro slot
  have keep (symbol : OriginalLateSymbol) (present : symbol ∈ word) : (originalLateSave field).accept (some symbol) = true := by
    change decide (some symbol ≠ some originalLateDivider) = true
    exact decide_eq_true fun eq => safe (Option.some.inj eq ▸ present)
  have run := (originalLateSave field).run (host := originalLateProgram) rfl word (originalLateDivider :: rest) tapes shape keep rfl
  simpa only [slot,originalLateSave,StackPrefixMove.afterTapes,List.tail_cons,List.nil_append,
    OriginalLateRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalOriginalMachine,originalLateCfg] using run

private def originalLateReadFields (graph demand all sample rest : OriginalLateWord)
    (validGraph : originalLateDivider ∉ graph) (validDemand : originalLateDivider ∉ demand)
    (validAll : originalLateDivider ∉ all) (validSample : originalLateDivider ∉ sample) :
    let input := graph ++ originalLateDivider :: (demand ++ originalLateDivider ::
      (all ++ originalLateDivider :: (sample ++ originalLateDivider :: rest)))
    OriginalLateRun (originalLateCfg (some (.save .graph)) (originalLateTapes input [] [] [] []))
      (originalLateCfg (some (.divider false)) (originalLateTapes rest graph.reverse demand.reverse all.reverse sample.reverse))
      (graph.length+demand.length+all.length+sample.length+4) := by
  intro input
  let afterAll := sample ++ originalLateDivider :: rest
  let afterDemand := all ++ originalLateDivider :: afterAll
  let afterGraph := demand ++ originalLateDivider :: afterDemand
  let start := originalLateTapes input [] [] [] []
  let withGraph := originalLateTapes afterGraph graph.reverse [] [] []
  let withDemand := originalLateTapes afterDemand graph.reverse demand.reverse [] []
  let withAll := originalLateTapes afterAll graph.reverse demand.reverse all.reverse []
  have saveGraph := originalLateSaveRun .graph graph afterGraph start rfl validGraph
  change OriginalLateRun (originalLateCfg (some (.save .graph)) start)
    (originalLateCfg (some (.save .demand)) (Function.update (Function.update start 49 (graph.reverse ++ [])) 48 afterGraph)) _ at saveGraph
  simp only [start,originalLateSetGraph,originalLateSetLive,List.append_nil] at saveGraph
  have saveDemand := originalLateSaveRun .demand demand afterDemand withGraph rfl validDemand
  change OriginalLateRun (originalLateCfg (some (.save .demand)) withGraph)
    (originalLateCfg (some (.save .allProbes)) (Function.update (Function.update withGraph 50 (demand.reverse ++ [])) 48 afterDemand)) _ at saveDemand
  simp only [withGraph,originalLateSetDemand,originalLateSetLive,List.append_nil] at saveDemand
  have saveAll := originalLateSaveRun .allProbes all afterAll withDemand rfl validAll
  change OriginalLateRun (originalLateCfg (some (.save .allProbes)) withDemand)
    (originalLateCfg (some (.save .sampledProbes)) (Function.update (Function.update withDemand 51 (all.reverse ++ [])) 48 afterAll)) _ at saveAll
  simp only [withDemand,originalLateSetAll,originalLateSetLive,List.append_nil] at saveAll
  have saveSample := originalLateSaveRun .sampledProbes sample rest withAll rfl validSample
  change OriginalLateRun (originalLateCfg (some (.save .sampledProbes)) withAll)
    (originalLateCfg (some (.divider false)) (Function.update (Function.update withAll 52 (sample.reverse ++ [])) 48 rest)) _ at saveSample
  simp only [withAll,originalLateSetSample,originalLateSetLive,List.append_nil] at saveSample
  convert originalLateThen (originalLateThen (originalLateThen saveGraph saveDemand) saveAll) saveSample using 1
  omega

private noncomputable def originalLatePacket (allQuery : Bool) (graph demand all sample live : OriginalLateWord) :
    let probes := if allQuery then all else sample
    let result := demand ++ (probes ++ originalLateBoundary :: (graph ++ originalLateDivider :: live))
    let next := if allQuery then .query OriginalLateQuery.main else .divider true
    OriginalLateRun (originalLateCfg (some (.divider allQuery))
      (originalLateTapes live graph.reverse demand.reverse all.reverse sample.reverse))
      (originalLateCfg (some next) (originalLateTapes result graph.reverse demand.reverse
        (if allQuery then [] else all.reverse) (if allQuery then sample.reverse else [])))
      (2*graph.length+2*demand.length+probes.length+7) := by
  intro probes result next
  let openWord := originalLateDivider :: live
  let start := originalLateTapes live graph.reverse demand.reverse all.reverse sample.reverse
  let marked := originalLateTapes openWord graph.reverse demand.reverse all.reverse sample.reverse
  have marker : OriginalLateRun (originalLateCfg (some (.divider allQuery)) start)
      (originalLateCfg (some (.copyGraph allQuery)) marked) 1 := by
    apply originalLateOne
    change some (originalLateCfg (some (.copyGraph allQuery)) (Function.update start 48 openWord)) = _
    simp only [start,marked,originalLateSetLive]
  let withGraph := originalLateTapes (graph++openWord) graph.reverse demand.reverse all.reverse sample.reverse
  have copyGraph := (originalLateCopy true allQuery).run (host := originalLateProgram) rfl rfl graph.reverse marked rfl rfl
  change OriginalLateRun (originalLateCfg (some (.copyGraph allQuery)) marked)
    (originalLateCfg (some (.markProbes allQuery)) (Function.update marked 48 (graph.reverse.reverse ++ openWord))) _ at copyGraph
  simp only [marked,originalLateSetLive,List.reverse_reverse,List.length_reverse] at copyGraph
  let markedWord := originalLateBoundary :: (graph++openWord)
  let withBoundary := originalLateTapes markedWord graph.reverse demand.reverse all.reverse sample.reverse
  have separator : OriginalLateRun (originalLateCfg (some (.markProbes allQuery)) withGraph)
      (originalLateCfg (some (.prependProbes allQuery)) withBoundary) 1 := by
    apply originalLateOne
    change some (originalLateCfg (some (.prependProbes allQuery)) (Function.update withGraph 48 markedWord)) = _
    simp only [withGraph,withBoundary,originalLateSetLive]
  let remAll := if allQuery then [] else all.reverse
  let remSample := if allQuery then sample.reverse else []
  let withProbes := originalLateTapes (probes++markedWord) graph.reverse demand.reverse remAll remSample
  have source : withBoundary (originalLatePrependProbes allQuery).source = probes.reverse := by cases allQuery <;> rfl
  have released := (originalLatePrependProbes allQuery).runAll (host := originalLateProgram) rfl probes.reverse withBoundary source rfl
  change OriginalLateRun (originalLateCfg (some (.prependProbes allQuery)) withBoundary)
    (originalLateCfg (some (.copyDemand allQuery))
      (Function.update (Function.update withBoundary 48 (probes.reverse.reverse++markedWord))
        (if allQuery then 51 else 52) [])) _ at released
  have transfer : Function.update (originalLateTapes (probes++markedWord) graph.reverse demand.reverse all.reverse sample.reverse)
      (if allQuery then 51 else 52) [] = withProbes := by
    cases allQuery
    · exact originalLateSetSample _ _ _ _ _ _
    · exact originalLateSetAll _ _ _ _ _ _
  simp only [withBoundary,originalLateSetLive,List.reverse_reverse,List.length_reverse,transfer] at released
  have copyDemand := (originalLateCopy false allQuery).run (host := originalLateProgram) rfl rfl demand.reverse withProbes rfl rfl
  change OriginalLateRun (originalLateCfg (some (.copyDemand allQuery)) withProbes)
    (originalLateCfg (some next) (Function.update withProbes 48 (demand.reverse.reverse++(probes++markedWord)))) _ at copyDemand
  simp only [withProbes,originalLateSetLive,List.reverse_reverse,List.length_reverse] at copyDemand
  convert originalLateThen (originalLateThen (originalLateThen (originalLateThen marker copyGraph) separator) released) copyDemand using 1
  omega

private theorem originalLateGraphSafe {n : ℕ} (graph : List (Fin n × Fin n)) :
    originalLateDivider ∉ steinerUnaryOriginalLateGraph graph := by
  intro member
  rcases List.mem_map.mp member with ⟨_,_,equal⟩
  cases equal

private theorem originalLateFieldSafe (value : ℕ) : originalLateDivider ∉ originalLateField value := by
  intro member
  rcases List.mem_append.mp member with tally | boundary
  · have equal := List.eq_of_mem_replicate tally
    cases equal
  · have equal := List.mem_singleton.mp boundary
    cases equal

private theorem originalLateDemandSafe {n : ℕ} (demand : Fin n × Fin n) :
    originalLateDivider ∉ steinerUnaryOriginalLateDemand demand := by
  intro member
  rcases List.mem_append.mp member with first | second
  · exact originalLateFieldSafe demand.1.val first
  · exact originalLateFieldSafe demand.2.val second

private theorem originalLateProbesSafe {n : ℕ} (probes : List (Fin n)) :
    originalLateDivider ∉ encodeSteinerUnaryIntervalVertexSummary probes := by
  intro member
  rcases List.mem_map.mp member with ⟨_,_,equal⟩
  cases equal

private theorem originalLateQueryPacket {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (candidates : List (Fin n)) :
    encodeSteinerUnaryIntervalVertices graph demand candidates = steinerUnaryOriginalLateDemand demand ++
      (encodeSteinerUnaryIntervalVertexSummary candidates ++ originalLateBoundary :: steinerUnaryOriginalLateGraph graph) := by
  change originalLateField demand.1.val ++ (originalLateField demand.2.val ++ _) =
    (originalLateField demand.1.val ++ originalLateField demand.2.val) ++ _
  rw [List.append_assoc]
  rfl

private theorem originalLatePreparedShape {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (sample : List (Fin n)) (threshold : ℕ) (suffix : OriginalLateWord) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let demandWord := steinerUnaryOriginalLateDemand demand
    let allWord := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    let sampleWord := encodeSteinerUnaryIntervalVertexSummary sample
    encodeSteinerUnaryLateIntervalQuery graph demand sample threshold suffix =
      demandWord ++ (allWord ++ originalLateBoundary :: (graphWord ++ originalLateDivider ::
        (demandWord ++ (sampleWord ++ originalLateBoundary :: (graphWord ++ originalLateDivider ::
          (originalLateField threshold ++ originalLateDivider :: suffix)))))) := by
  intro graphWord demandWord allWord sampleWord
  simp only [encodeSteinerUnaryLateIntervalQuery,originalLateQueryPacket,List.append_assoc,List.cons_append,
    graphWord,demandWord,allWord,sampleWord]
  rfl

private noncomputable def originalLateClassify {input output : OriginalLateWord} {ticks : ℕ} (graph demand : OriginalLateWord)
    (run : TM2OutputsInTime OriginalLateQuery input (some output) ticks) :
    OriginalLateRun (originalLateCfg (some (.query OriginalLateQuery.main)) (originalLateTapes input graph demand [] []))
      (originalLateCfg (some .finish) (originalLateTapes output graph demand [] [])) ticks := by
  let extra := originalLateTapes [] graph demand [] []
  have blank (port : Fin 49) : extra (originalLateSlots port) = [] := by
    have small : (originalLateSlots port).val < 49 := port.isLt
    have offGraph : originalLateSlots port ≠ 49 := fun equal => by rw [equal] at small; omega
    have offDemand : originalLateSlots port ≠ 50 := fun equal => by rw [equal] at small; omega
    simp only [extra,originalLateTapes,offGraph,offDemand,ite_false,ite_self]
  have start := StackIndexEmbedding.mountedReturn_singleton originalLateSlots originalLateTag .finish extra blank rfl
    (initList OriginalLateQuery input) OriginalLateQuery.k₀ input (.query OriginalLateQuery.main)
    originalLateInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalLateSlots originalLateTag .finish extra blank rfl
    (haltList OriginalLateQuery output) OriginalLateQuery.k₁ output .finish originalLateInitial rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run originalLateSlots originalLateTag .finish extra
    (base := OriginalLateQuery.m) (host := originalLateProgram) (fun _ => rfl) run
  rw [start,stop] at lifted
  change OriginalLateRun (originalLateCfg (some (.query OriginalLateQuery.main)) (Function.update extra 48 input))
    (originalLateCfg (some .finish) (Function.update extra 48 output)) ticks at lifted
  simpa only [extra,originalLateSetLive] using lifted

/-- Charge the native framing and the interval queries at at most twice the original prefix length. -/
noncomputable def steinerUnaryLateIntervalOriginalClock : Polynomial ℕ :=
  steinerUnaryLateIntervalQueryClock.comp (Polynomial.C 2 * Polynomial.X) + Polynomial.C 5 * Polynomial.X + Polynomial.C 19

private theorem originalLateClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1000000 in
/-- Run the exact late interval decision from one graph and request, keeping archives for later service. -/
noncomputable def steinerUnaryLateIntervalOriginalMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (sample : List (Fin n)) (ordered : sample.Pairwise (· ≤ ·))
    (threshold : ℕ) (suffix : OriginalLateWord) :
    let input := encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold suffix
    let graphWord := steinerUnaryOriginalLateGraph graph
    let demandWord := steinerUnaryOriginalLateDemand demand
    let route := steinerLateIntervalRoute threshold (reachInterval graph.toFinset demand).card (hitHub graph.toFinset sample.toFinset demand)
    let output := steinerUnaryLateIntervalRouteReply route suffix
    let prefixLength := (encodeSteinerUnaryLateIntervalOriginal graph demand sample threshold []).length
    EvalsToInTime steinerUnaryLateIntervalOriginalMachine.step (initList steinerUnaryLateIntervalOriginalMachine input)
      (some ⟨none,originalLateInitial,originalLateTapes output graphWord.reverse demandWord.reverse [] []⟩)
      (steinerUnaryLateIntervalOriginalClock.eval prefixLength) := by
  intro input graphWord demandWord route output prefixLength
  let allWord := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let sampleWord := encodeSteinerUnaryIntervalVertexSummary sample
  let quota := originalLateField threshold
  let tail := quota ++ originalLateDivider :: suffix
  let afterSample := demandWord ++ (sampleWord ++ originalLateBoundary :: (graphWord ++ originalLateDivider :: tail))
  let packed := encodeSteinerUnaryLateIntervalQuery graph demand sample threshold suffix
  let packedPrefix := (encodeSteinerUnaryLateIntervalQuery graph demand sample threshold []).length
  have read := originalLateReadFields graphWord demandWord allWord sampleWord tail (originalLateGraphSafe graph)
    (originalLateDemandSafe demand) (originalLateProbesSafe (List.finRange n)) (originalLateProbesSafe sample)
  have buildSample := originalLatePacket false graphWord demandWord allWord sampleWord tail
  have buildAll := originalLatePacket true graphWord demandWord allWord [] afterSample
  have combined := originalLateThen (originalLateThen read buildSample) buildAll
  have shape : packed = demandWord ++ (allWord ++ originalLateBoundary :: (graphWord ++ originalLateDivider :: afterSample)) :=
    originalLatePreparedShape graph demand sample threshold suffix
  change OriginalLateRun (originalLateCfg (some (.save .graph)) (originalLateTapes input [] [] [] []))
    (originalLateCfg (some (.query OriginalLateQuery.main))
      (originalLateTapes (demandWord ++ (allWord ++ originalLateBoundary :: (graphWord ++ originalLateDivider :: afterSample)))
        graphWord.reverse demandWord.reverse [] [])) _ at combined
  rw [← shape] at combined
  have classified := originalLateClassify graphWord.reverse demandWord.reverse
    (steinerUnaryLateIntervalQueryMachine_run graph demand sample ordered threshold suffix)
  have halted : OriginalLateRun (originalLateCfg (some .finish) (originalLateTapes output graphWord.reverse demandWord.reverse [] []))
      (originalLateCfg none (originalLateTapes output graphWord.reverse demandWord.reverse [] [])) 1 := originalLateOne rfl
  have joined := originalLateThen (originalLateThen combined classified) halted
  change OriginalLateRun (originalLateCfg (some (.save .graph)) (originalLateTapes input [] [] [] []))
    (originalLateCfg none (originalLateTapes output graphWord.reverse demandWord.reverse [] []))
    (graphWord.length+demandWord.length+allWord.length+sampleWord.length+4+
      (2*graphWord.length+2*demandWord.length+sampleWord.length+7)+
      (2*graphWord.length+2*demandWord.length+allWord.length+7)+
      steinerUnaryLateIntervalQueryClock.eval packedPrefix+1) at joined
  have initial : originalLateCfg (some (.save .graph)) (originalLateTapes input [] [] [] []) = initList OriginalLateHost input := by
    apply congrArg (TM2.Cfg.mk (some (OriginalLateLabel.save .graph)) originalLateInitial)
    funext port
    simp only [originalLateTapes,ite_self]
    rfl
  rw [initial] at joined
  have initialSize : prefixLength = graphWord.length+demandWord.length+allWord.length+sampleWord.length+quota.length+5 := by
    simp only [prefixLength,encodeSteinerUnaryLateIntervalOriginal,graphWord,demandWord,allWord,sampleWord,quota,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have packedSize : packedPrefix = 2*graphWord.length+2*demandWord.length+allWord.length+sampleWord.length+quota.length+5 := by
    simp only [packedPrefix,originalLatePreparedShape,graphWord,demandWord,allWord,sampleWord,quota,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have nativeTime : steinerUnaryLateIntervalQueryClock.eval packedPrefix ≤ steinerUnaryLateIntervalQueryClock.eval (2*prefixLength) :=
    originalLateClockMono _ (show packedPrefix ≤ 2*prefixLength by omega)
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateIntervalOriginalClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega


/-- Every input endpoint and its delimiter occupy at most one dimension's worth of unary symbols. -/
theorem encodeSteinerUnaryCutRowStream_length_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream rows).length ≤ 2*n*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [encodeSteinerUnaryCutRowStream,List.length_map] at ih ⊢
    rw [List.map_cons,show steinerUnaryArcValues row = (row.1.val,row.2.val) from rfl,
      encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
    have source := row.1.isLt
    have target := row.2.isLt
    omega

/-- The clipped cutoff has precisely the same thin pairs as the supplied cutoff. -/
theorem thinInterval_clipped_iff {n : ℕ} (G : Arcs (Fin n)) (demand : Fin n × Fin n) (threshold : ℕ) :
    (reachInterval G demand).card ≤ min threshold n ↔ (reachInterval G demand).card ≤ threshold := by
  have size : (reachInterval G demand).card ≤ n := by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (reachInterval G demand))
  exact ⟨fun h => h.trans (min_le_left _ _),fun h => le_min h size⟩

/-- Native binary classification from the original graph, with no sampled hubs. The
cutoff is clipped at the dimension before constructing the unary field. -/
noncomputable def steinerUnaryStandaloneThinClassifier_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (suffix : OriginalLateWord) :
    let input := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) suffix
    let prefixWord := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []
    let allowed := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if allowed then .thin else .missedThick
    let output := steinerUnaryLateIntervalRouteReply mode suffix
    EvalsToInTime OriginalLateHost.step (initList OriginalLateHost input)
      (some ⟨none,originalLateInitial,originalLateTapes output (steinerUnaryOriginalLateGraph graph).reverse
        (steinerUnaryOriginalLateDemand demand).reverse [] []⟩)
      (steinerUnaryLateIntervalOriginalClock.eval prefixWord.length) := by
  intro input prefixWord allowed mode output
  let G := graph.toFinset
  have noHub : hitHub G (([] : List (Fin n)).toFinset) demand = none := by
    simp [hitHub,least?_eq_none]
  have route : steinerLateIntervalRoute (min threshold n) (reachInterval G demand).card
      (hitHub G (([] : List (Fin n)).toFinset) demand) = mode := by
    rw [noHub]
    change (if min threshold n < (reachInterval G demand).card then .missedThick else .thin) = mode
    by_cases fits : (reachInterval G demand).card ≤ threshold
    · rw [ite_eq_right (not_lt_of_ge ((thinInterval_clipped_iff G demand threshold).mpr fits))]
      exact (ite_eq_left fits).symm
    · rw [ite_eq_left (lt_of_not_ge (fun h => fits ((thinInterval_clipped_iff G demand threshold).mp h)))]
      exact (ite_eq_right fits).symm
  have run := steinerUnaryLateIntervalOriginalMachine_run graph demand [] List.Pairwise.nil (min threshold n) suffix
  change EvalsToInTime OriginalLateHost.step (initList OriginalLateHost input)
    (some ⟨none,originalLateInitial,originalLateTapes
      (steinerUnaryLateIntervalRouteReply (steinerLateIntervalRoute (min threshold n)
        (reachInterval G demand).card (hitHub G (([] : List (Fin n)).toFinset) demand)) suffix)
      (steinerUnaryOriginalLateGraph graph).reverse (steinerUnaryOriginalLateDemand demand).reverse [] []⟩)
    (steinerUnaryLateIntervalOriginalClock.eval prefixWord.length) at run
  rw [route] at run
  exact run

/-- The encoded classifier prefix is polynomial in the original dimension and arc count,
even when the supplied cutoff is larger than the dimension. -/
theorem steinerUnaryStandaloneThinClassifier_prefix_length {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) :
    (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []).length ≤
      2*n*(graph.length+n)+4*n+8 := by
  have rows := encodeSteinerUnaryCutRowStream_length_le graph
  have raw : (steinerUnaryOriginalLateGraph graph).length ≤ n+1+2*n*graph.length := by
    simp only [steinerUnaryOriginalLateGraph,encodeSteinerUnaryGraphHopCodes,List.length_map,
      encodeSteinerUnaryGraphQueryFrame_length]
    simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using Nat.add_le_add_left rows (n+1)
  have queries := encodeSteinerUnaryCutRowStream_length_le ((List.finRange n).map (fun v => (v,v)))
  have probe : (encodeSteinerUnaryIntervalVertexSummary (List.finRange n)).length ≤ 2*n*n := by
    simpa only [encodeSteinerUnaryIntervalVertexSummary,List.length_map,List.length_finRange] using queries
  have source := demand.1.isLt
  have target := demand.2.isLt
  have clipped : min threshold n ≤ n := min_le_right _ _
  simp only [encodeSteinerUnaryLateIntervalOriginal,steinerUnaryOriginalLateDemand,originalLateField,
    List.length_append,List.length_cons,List.length_replicate,List.length_nil,
    show encodeSteinerUnaryIntervalVertexSummary ([] : List (Fin n)) = [] from rfl,Nat.mul_add]
  omega

end OnlineReachabilityPreservers
