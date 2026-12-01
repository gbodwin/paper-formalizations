import OnlineReachabilityPreservers.SteinerUnarySccAdjacencyInsertMachine

/-! Deduplicate the projected directed adjacency with its original source insertion order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccAdjacencyRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev SccAdjacencyRowsWord := List SccAdjacencyRowsSymbol
private abbrev SccAdjacencyRowsChild := steinerUnarySccAdjacencyInsertMachine
private def sccAdjacencyRowsDivider : SccAdjacencyRowsSymbol := steinerGraphSeedEarlyDivider
private def sccAdjacencyRowsEnd : SccAdjacencyRowsSymbol := steinerGraphSeedWordSymbol none
private def sccAdjacencyRowsTally : SccAdjacencyRowsSymbol := steinerGraphSeedWordSymbol (some true)
private def sccAdjacencyRowsKey (rank : ℕ) : SccAdjacencyRowsWord :=
  List.replicate rank sccAdjacencyRowsTally++[sccAdjacencyRowsEnd]

/-- The complete projected pair stream precedes its boundary and the opaque following word. -/
def encodeSteinerUnarySccAdjacencyRows {n : ℕ} (rows : List (Fin n × Fin n))
    (suffix : SccAdjacencyRowsWord) : SccAdjacencyRowsWord :=
  encodeSteinerUnaryCutRowStream rows++sccAdjacencyRowsDivider::suffix

/-- Use the exact source insertion order, which prepends each first occurrence. -/
def steinerUnarySccAdjacencyRowsAnswer {n : ℕ} (rows : List (Fin n × Fin n)) : SccAdjacencyRowsWord :=
  encodeSteinerUnaryCutRowStream (insertListWithChecks rows []).1

private instance : DecidableEq SccAdjacencyRowsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccAdjacencyRowsSymbol := SccAdjacencyRowsChild.Γk₀Fin
private instance : Fintype SccAdjacencyRowsChild.Λ := SccAdjacencyRowsChild.ΛFin
private instance : Fintype SccAdjacencyRowsChild.σ := SccAdjacencyRowsChild.σFin

private inductive SccAdjacencyRowsTransfer where
  | readSource | readTarget | saveSeen | placeSeen | placeArc
  deriving DecidableEq

private instance : Fintype SccAdjacencyRowsTransfer where
  elems := {.readSource,.readTarget,.saveSeen,.placeSeen,.placeArc}
  complete phase := by cases phase <;> decide

private inductive SccAdjacencyRowsLabel where
  | next
  | transfer (phase : SccAdjacencyRowsTransfer)
  | markSeen | markArc
  | insert (state : SccAdjacencyRowsChild.Λ)
  deriving Fintype

private abbrev SccAdjacencyRowsRegister := Option SccAdjacencyRowsSymbol × SccAdjacencyRowsChild.σ
private abbrev SccAdjacencyRowsCode :=
  StackMachineTag.Program (Fin 11) SccAdjacencyRowsSymbol SccAdjacencyRowsLabel SccAdjacencyRowsRegister
private def sccAdjacencyRowsInitial : SccAdjacencyRowsRegister := (none,SccAdjacencyRowsChild.initialState)
private def sccAdjacencyRowsRecord (seen : Option SccAdjacencyRowsSymbol) : SccAdjacencyRowsRegister :=
  (seen,SccAdjacencyRowsChild.initialState)
private def sccAdjacencyRowsNext (label : SccAdjacencyRowsLabel) : SccAdjacencyRowsCode :=
  load (fun _ => sccAdjacencyRowsInitial) (goto fun _ => label)

private def sccAdjacencyRowsSlots : Fin 8 ↪ Fin 11 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def sccAdjacencyRowsTag : StackMachineTag SccAdjacencyRowsSymbol SccAdjacencyRowsSymbol
    SccAdjacencyRowsChild.Λ SccAdjacencyRowsLabel SccAdjacencyRowsChild.σ SccAdjacencyRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .insert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccAdjacencyRowsMove (source destination : Fin 11) (apart : source ≠ destination)
    (delimiter : Option SccAdjacencyRowsSymbol) (closing : SccAdjacencyRowsWord)
    (again : SccAdjacencyRowsTransfer) (after : SccAdjacencyRowsLabel) :
    StackPrefixMove (Fin 11) SccAdjacencyRowsSymbol SccAdjacencyRowsLabel SccAdjacencyRowsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := closing
  again := .transfer again
  after := some after
  initial := sccAdjacencyRowsInitial
  record := sccAdjacencyRowsRecord
  read := Prod.fst
  read_record _ := rfl

private def sccAdjacencyRowsPart : SccAdjacencyRowsTransfer →
    StackPrefixMove (Fin 11) SccAdjacencyRowsSymbol SccAdjacencyRowsLabel SccAdjacencyRowsRegister
  | .readSource => sccAdjacencyRowsMove 8 9 (by decide) (some sccAdjacencyRowsEnd) [sccAdjacencyRowsEnd]
      .readSource (.transfer .readTarget)
  | .readTarget => sccAdjacencyRowsMove 8 9 (by decide) (some sccAdjacencyRowsEnd) [sccAdjacencyRowsEnd]
      .readTarget (.transfer .saveSeen)
  | .saveSeen => sccAdjacencyRowsMove 7 10 (by decide) none [] .saveSeen .markSeen
  | .placeSeen => sccAdjacencyRowsMove 10 0 (by decide) none [] .placeSeen .markArc
  | .placeArc => sccAdjacencyRowsMove 9 0 (by decide) none [] .placeArc (.insert SccAdjacencyRowsChild.main)

private def sccAdjacencyRowsMark (after : SccAdjacencyRowsLabel) : SccAdjacencyRowsCode :=
  push 0 (fun _ => sccAdjacencyRowsDivider) (sccAdjacencyRowsNext after)

private def sccAdjacencyRowsProgram : SccAdjacencyRowsLabel → SccAdjacencyRowsCode
  | .next => peek 8 (fun _ => sccAdjacencyRowsRecord) <|
      branch (fun r => decide (r.1 = some sccAdjacencyRowsDivider))
        (load (fun _ => sccAdjacencyRowsInitial) halt) (sccAdjacencyRowsNext (.transfer .readSource))
  | .transfer phase => (sccAdjacencyRowsPart phase).code
  | .markSeen => sccAdjacencyRowsMark (.transfer .placeSeen)
  | .markArc => sccAdjacencyRowsMark (.transfer .placeArc)
  | .insert state => StackIndexEmbedding.statement sccAdjacencyRowsSlots
      (sccAdjacencyRowsTag.returningStatement .next (SccAdjacencyRowsChild.m state))

/-- Process each projected arc with the same native directed membership and insertion worker. -/
abbrev steinerUnarySccAdjacencyRowsMachine : FinTM2 where
  K := Fin 11
  k₀ := 8
  k₁ := 7
  Γ _ := SccAdjacencyRowsSymbol
  Λ := SccAdjacencyRowsLabel
  σ := SccAdjacencyRowsRegister
  main := .next
  initialState := sccAdjacencyRowsInitial
  m := sccAdjacencyRowsProgram

private abbrev SccAdjacencyRowsHost := steinerUnarySccAdjacencyRowsMachine
private abbrev SccAdjacencyRowsTapes := Fin 11 → SccAdjacencyRowsWord

private def sccAdjacencyRowsTapes (live seen queue candidate scratch : SccAdjacencyRowsWord) : SccAdjacencyRowsTapes :=
  fun port => if port=0 then live else if port=7 then seen else if port=8 then queue
    else if port=9 then candidate else if port=10 then scratch else []

private def sccAdjacencyRowsCfg (label : Option SccAdjacencyRowsLabel)
    (live seen queue candidate scratch : SccAdjacencyRowsWord) : SccAdjacencyRowsHost.Cfg :=
  ⟨label,sccAdjacencyRowsInitial,sccAdjacencyRowsTapes live seen queue candidate scratch⟩

private abbrev SccAdjacencyRowsRun (first last : SccAdjacencyRowsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccAdjacencyRowsHost.step first (some last) ticks

/-- The deduplicated adjacency is on tape seven and the original boundary and suffix on tape eight. -/
def steinerUnarySccAdjacencyRowsHalted (following answer : SccAdjacencyRowsWord) :
    steinerUnarySccAdjacencyRowsMachine.Cfg := sccAdjacencyRowsCfg none [] answer following [] []

private def sccAdjacencyRowsOne {first last : SccAdjacencyRowsHost.Cfg}
    (step : SccAdjacencyRowsHost.step first = some last) : SccAdjacencyRowsRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccAdjacencyRowsThen {first middle last : SccAdjacencyRowsHost.Cfg} {x y : ℕ}
    (before : SccAdjacencyRowsRun first middle x) (after : SccAdjacencyRowsRun middle last y) :
    SccAdjacencyRowsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccAdjacencyRowsSetLive (live seen queue candidate scratch word : SccAdjacencyRowsWord) :
    Function.update (sccAdjacencyRowsTapes live seen queue candidate scratch) 0 word =
      sccAdjacencyRowsTapes word seen queue candidate scratch := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyRowsSetSeen (live seen queue candidate scratch word : SccAdjacencyRowsWord) :
    Function.update (sccAdjacencyRowsTapes live seen queue candidate scratch) 7 word =
      sccAdjacencyRowsTapes live word queue candidate scratch := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyRowsSetQueue (live seen queue candidate scratch word : SccAdjacencyRowsWord) :
    Function.update (sccAdjacencyRowsTapes live seen queue candidate scratch) 8 word =
      sccAdjacencyRowsTapes live seen word candidate scratch := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyRowsSetCandidate (live seen queue candidate scratch word : SccAdjacencyRowsWord) :
    Function.update (sccAdjacencyRowsTapes live seen queue candidate scratch) 9 word =
      sccAdjacencyRowsTapes live seen queue word scratch := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyRowsSetScratch (live seen queue candidate scratch word : SccAdjacencyRowsWord) :
    Function.update (sccAdjacencyRowsTapes live seen queue candidate scratch) 10 word =
      sccAdjacencyRowsTapes live seen queue candidate word := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyRowsPairShape {n : ℕ} (pair : Fin n × Fin n) :
    encodeSteinerUnaryCutRowStream [pair] = sccAdjacencyRowsKey pair.1.val++sccAdjacencyRowsKey pair.2.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,
    sccAdjacencyRowsKey,sccAdjacencyRowsTally,sccAdjacencyRowsEnd,List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]

private theorem sccAdjacencyRowsWordCons {n : ℕ} (arc : Fin n × Fin n) (tail : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::tail) =
      encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream tail := by
  unfold encodeSteinerUnaryCutRowStream
  rw [show (arc::tail).map steinerUnaryArcValues = [steinerUnaryArcValues arc]++tail.map steinerUnaryArcValues from rfl,
    encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private def sccAdjacencyRowsGate (queue seen : SccAdjacencyRowsWord) (finished : Bool)
    (actual : decide (queue.head? = some sccAdjacencyRowsDivider) = finished) :
    SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some .next) [] seen queue [] [])
      (sccAdjacencyRowsCfg (if finished then none else some (.transfer .readSource)) [] seen queue [] []) 1 := by
  apply sccAdjacencyRowsOne
  change some (TM2.stepAux (sccAdjacencyRowsProgram .next) sccAdjacencyRowsInitial
    (sccAdjacencyRowsTapes [] seen queue [] [])) = _
  simp only [sccAdjacencyRowsProgram,TM2.stepAux,show sccAdjacencyRowsTapes [] seen queue [] [] 8 = queue by rfl,
    sccAdjacencyRowsRecord,actual]
  cases finished <;> rfl

private def sccAdjacencyRowsReadKey (phase : SccAdjacencyRowsTransfer) (after : SccAdjacencyRowsLabel)
    (on : sccAdjacencyRowsProgram (.transfer phase) =
      (sccAdjacencyRowsMove 8 9 (by decide) (some sccAdjacencyRowsEnd) [sccAdjacencyRowsEnd] phase after).code)
    (rank : ℕ) (remaining seen candidate : SccAdjacencyRowsWord) :
    SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer phase)) [] seen
      (sccAdjacencyRowsKey rank++remaining) candidate [])
      (sccAdjacencyRowsCfg (some after) [] seen remaining ((sccAdjacencyRowsKey rank).reverse++candidate) [])
      (rank+1) := by
  let tapes := sccAdjacencyRowsTapes [] seen (sccAdjacencyRowsKey rank++remaining) candidate []
  let part := sccAdjacencyRowsMove 8 9 (by decide) (some sccAdjacencyRowsEnd) [sccAdjacencyRowsEnd] phase after
  have input : tapes part.source = List.replicate rank sccAdjacencyRowsTally++sccAdjacencyRowsEnd::remaining := by
    change sccAdjacencyRowsKey rank++remaining = _
    simp only [sccAdjacencyRowsKey,List.append_assoc,List.singleton_append]
  have moved := part.runUnary (host := sccAdjacencyRowsProgram) on sccAdjacencyRowsTally rank
    (sccAdjacencyRowsEnd::remaining) tapes input rfl rfl
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer phase)) [] seen
      (sccAdjacencyRowsKey rank++remaining) candidate [])
    ⟨some after,sccAdjacencyRowsInitial,Function.update (Function.update tapes 9
      ([sccAdjacencyRowsEnd]++(List.replicate rank sccAdjacencyRowsTally).reverse++candidate)) 8 remaining⟩
    (rank+1) at moved
  simp only [tapes,sccAdjacencyRowsSetCandidate,sccAdjacencyRowsSetQueue,List.reverse_replicate,List.singleton_append] at moved
  have reverseKey : (sccAdjacencyRowsKey rank).reverse = sccAdjacencyRowsEnd::List.replicate rank sccAdjacencyRowsTally := by
    simp [sccAdjacencyRowsKey,List.reverse_append]
  rw [reverseKey]
  exact moved

private def sccAdjacencyRowsMarkStep (label after : SccAdjacencyRowsLabel)
    (instruction : sccAdjacencyRowsProgram label = sccAdjacencyRowsMark after) (tapes : SccAdjacencyRowsTapes) :
    SccAdjacencyRowsRun ⟨some label,sccAdjacencyRowsInitial,tapes⟩
      ⟨some after,sccAdjacencyRowsInitial,Function.update tapes 0 (sccAdjacencyRowsDivider::tapes 0)⟩ 1 := by
  apply sccAdjacencyRowsOne
  change some (TM2.stepAux (sccAdjacencyRowsProgram label) sccAdjacencyRowsInitial tapes) = _
  rw [instruction]
  rfl

private def sccAdjacencyRowsFrame {n : ℕ} (edge : Fin n × Fin n)
    (seen remaining : SccAdjacencyRowsWord) :
    let arc := encodeSteinerUnaryCutRowStream [edge]
    let input := arc++sccAdjacencyRowsDivider::(seen++[sccAdjacencyRowsDivider])
    SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer .readSource)) [] seen (arc++remaining) [] [])
      (sccAdjacencyRowsCfg (some (.insert SccAdjacencyRowsChild.main)) input [] remaining [] [])
      (2*arc.length+2*seen.length+5) := by
  intro arc input
  let src := sccAdjacencyRowsKey edge.1.val
  let dst := sccAdjacencyRowsKey edge.2.val
  have arcShape : arc = src++dst := sccAdjacencyRowsPairShape edge
  have first := sccAdjacencyRowsReadKey .readSource (.transfer .readTarget) rfl edge.1.val (dst++remaining) seen []
  have second := sccAdjacencyRowsReadKey .readTarget (.transfer .saveSeen) rfl edge.2.val remaining seen (src.reverse++[])
  have read := sccAdjacencyRowsThen first second
  have inputStart : src++(dst++remaining) = arc++remaining := by rw [arcShape,List.append_assoc]
  have reverseArc : dst.reverse++(src.reverse++[]) = arc.reverse := by
    rw [arcShape,List.reverse_append,List.append_nil]
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer .readSource)) [] seen (src++(dst++remaining)) [] [])
    (sccAdjacencyRowsCfg (some (.transfer .saveSeen)) [] seen remaining (dst.reverse++(src.reverse++[])) [])
    (edge.1.val+1+(edge.2.val+1)) at read
  rw [inputStart,reverseArc] at read
  let initial := sccAdjacencyRowsTapes [] seen remaining arc.reverse []
  have saved := (sccAdjacencyRowsPart .saveSeen).runAll (host := sccAdjacencyRowsProgram) rfl seen initial rfl rfl
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer .saveSeen)) [] seen remaining arc.reverse [])
    ⟨some .markSeen,sccAdjacencyRowsInitial,Function.update (Function.update initial 10 ([]++seen.reverse++[])) 7 []⟩
    (seen.length+1) at saved
  simp only [initial,List.nil_append,List.append_nil,sccAdjacencyRowsSetScratch,sccAdjacencyRowsSetSeen] at saved
  let markSeen := sccAdjacencyRowsTapes [] [] remaining arc.reverse seen.reverse
  have dividerOne := sccAdjacencyRowsMarkStep .markSeen (.transfer .placeSeen) rfl markSeen
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some .markSeen) [] [] remaining arc.reverse seen.reverse)
    ⟨some (.transfer .placeSeen),sccAdjacencyRowsInitial,Function.update markSeen 0 [sccAdjacencyRowsDivider]⟩ 1
    at dividerOne
  simp only [markSeen,sccAdjacencyRowsSetLive] at dividerOne
  let seenTapes := sccAdjacencyRowsTapes [sccAdjacencyRowsDivider] [] remaining arc.reverse seen.reverse
  have restored := (sccAdjacencyRowsPart .placeSeen).runAll (host := sccAdjacencyRowsProgram) rfl seen.reverse seenTapes rfl rfl
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer .placeSeen))
      [sccAdjacencyRowsDivider] [] remaining arc.reverse seen.reverse)
    ⟨some .markArc,sccAdjacencyRowsInitial,Function.update (Function.update seenTapes 0
      ([]++seen.reverse.reverse++[sccAdjacencyRowsDivider])) 10 []⟩ (seen.reverse.length+1) at restored
  simp only [seenTapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccAdjacencyRowsSetLive,sccAdjacencyRowsSetScratch] at restored
  let ready := seen++[sccAdjacencyRowsDivider]
  let markArc := sccAdjacencyRowsTapes ready [] remaining arc.reverse []
  have dividerTwo := sccAdjacencyRowsMarkStep .markArc (.transfer .placeArc) rfl markArc
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some .markArc) ready [] remaining arc.reverse [])
    ⟨some (.transfer .placeArc),sccAdjacencyRowsInitial,Function.update markArc 0 (sccAdjacencyRowsDivider::ready)⟩
    1 at dividerTwo
  simp only [markArc,sccAdjacencyRowsSetLive] at dividerTwo
  let arcTapes := sccAdjacencyRowsTapes (sccAdjacencyRowsDivider::ready) [] remaining arc.reverse []
  have placed := (sccAdjacencyRowsPart .placeArc).runAll (host := sccAdjacencyRowsProgram) rfl arc.reverse arcTapes rfl rfl
  change SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some (.transfer .placeArc))
      (sccAdjacencyRowsDivider::ready) [] remaining arc.reverse [])
    ⟨some (.insert SccAdjacencyRowsChild.main),sccAdjacencyRowsInitial,Function.update
      (Function.update arcTapes 0 ([]++arc.reverse.reverse++sccAdjacencyRowsDivider::ready)) 9 []⟩
    (arc.reverse.length+1) at placed
  simp only [arcTapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccAdjacencyRowsSetLive,sccAdjacencyRowsSetCandidate] at placed
  have moved := sccAdjacencyRowsThen (sccAdjacencyRowsThen read saved) dividerOne
  have framed := sccAdjacencyRowsThen (sccAdjacencyRowsThen (sccAdjacencyRowsThen moved restored) dividerTwo) placed
  have arcLength : arc.length = edge.1.val+1+(edge.2.val+1) := by
    rw [arcShape]
    simp only [src,dst,sccAdjacencyRowsKey,List.length_append,List.length_replicate,List.length_singleton]
  have time : edge.1.val+1+(edge.2.val+1)+(seen.length+1)+1+(seen.length+1)+1+(arc.length+1) =
      2*arc.length+2*seen.length+5 := by omega
  rw [time] at framed
  exact framed

private theorem sccAdjacencyRowsMountedTapes (live seen queue : SccAdjacencyRowsWord)
    (tapes : Fin 8 → SccAdjacencyRowsWord)
    (shape : ∀ i, tapes i = if i=0 then live else if i=7 then seen else []) :
    StackIndexEmbedding.tapesAt sccAdjacencyRowsSlots (fun i => (tapes i).map id)
        (sccAdjacencyRowsTapes [] [] queue [] []) =
      sccAdjacencyRowsTapes live seen queue [] [] := by
  funext port
  by_cases mounted : ∃ i, sccAdjacencyRowsSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccAdjacencyRowsSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notLive : port ≠ 0 := (outside 0).symm
    have notSeen : port ≠ 7 := (outside 7).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccAdjacencyRowsTapes,notLive,notSeen,ite_false]

private noncomputable def sccAdjacencyRowsRunInsert {n : ℕ} (edge : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (queue : SccAdjacencyRowsWord) :
    let input := encodeSteinerUnarySccAdjacencyInsert edge seen []
    let answer := encodeSteinerUnaryCutRowStream (steinerUnarySccAdjacencyInsertRows edge seen)
    SccAdjacencyRowsRun
      (sccAdjacencyRowsCfg (some (.insert SccAdjacencyRowsChild.main)) input [] queue [] [])
      (sccAdjacencyRowsCfg (some .next) [] answer queue [] []) (steinerUnarySccAdjacencyInsertClock.eval input.length) := by
  intro input answer
  let extra := sccAdjacencyRowsTapes [] [] queue [] []
  let first := initList SccAdjacencyRowsChild input
  let last := steinerUnarySccAdjacencyInsertHalted [] answer
  let mount := StackIndexEmbedding.mountedReturn sccAdjacencyRowsSlots sccAdjacencyRowsTag .next extra
  have trace := StackIndexEmbedding.mountedReturn_run sccAdjacencyRowsSlots sccAdjacencyRowsTag .next extra
    (base := SccAdjacencyRowsChild.m) (host := sccAdjacencyRowsProgram) (fun _ => rfl)
    (steinerUnarySccAdjacencyInsertMachine_run edge seen [])
  have enter : mount first =
      sccAdjacencyRowsCfg (some (.insert SccAdjacencyRowsChild.main)) input [] queue [] [] := by
    apply congrArg (fun tapes : SccAdjacencyRowsTapes =>
      (⟨some (.insert SccAdjacencyRowsChild.main),sccAdjacencyRowsInitial,tapes⟩ : SccAdjacencyRowsHost.Cfg))
    apply sccAdjacencyRowsMountedTapes
    intro i
    fin_cases i <;> rfl
  have leave : mount last = sccAdjacencyRowsCfg (some .next) [] answer queue [] [] := by
    apply congrArg (fun tapes : SccAdjacencyRowsTapes =>
      (⟨some .next,sccAdjacencyRowsInitial,tapes⟩ : SccAdjacencyRowsHost.Cfg))
    apply sccAdjacencyRowsMountedTapes
    intro i
    fin_cases i <;> rfl
  change SccAdjacencyRowsRun (mount first) (mount last) (steinerUnarySccAdjacencyInsertClock.eval input.length) at trace
  rw [enter,leave] at trace
  exact trace

private theorem sccAdjacencyRowsNotBoundary {n : ℕ} (edge : Fin n × Fin n) (rest : SccAdjacencyRowsWord) :
    decide ((encodeSteinerUnaryCutRowStream [edge]++rest).head? = some sccAdjacencyRowsDivider) = false := by
  rw [sccAdjacencyRowsPairShape,List.append_assoc]
  generalize edge.1.val = rank
  cases rank <;> rfl

private theorem sccAdjacencyRowsNextSize {n : ℕ} (edge : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnarySccAdjacencyInsertRows edge seen)).length ≤
      (encodeSteinerUnaryCutRowStream [edge]).length+(encodeSteinerUnaryCutRowStream seen).length := by
  unfold steinerUnarySccAdjacencyInsertRows
  split
  · exact Nat.le_add_left _ _
  · rw [sccAdjacencyRowsWordCons,List.length_append]

private theorem sccAdjacencyRowsSourceStep {n : ℕ} (arc : Fin n × Fin n) (later seen : List (Fin n × Fin n)) :
    (insertListWithChecks (arc::later) seen).1 =
      (insertListWithChecks later (steinerUnarySccAdjacencyInsertRows arc seen)).1 := by
  rw [steinerUnarySccAdjacencyInsertRows_source]
  rfl

private noncomputable def sccAdjacencyRowsLoop {n : ℕ} (arcs seen : List (Fin n × Fin n))
    (suffix : SccAdjacencyRowsWord) :
    let queue := encodeSteinerUnarySccAdjacencyRows arcs suffix
    let history := encodeSteinerUnaryCutRowStream seen
    let answer := encodeSteinerUnaryCutRowStream (insertListWithChecks arcs seen).1
    let size := (encodeSteinerUnaryCutRowStream arcs).length+history.length
    SccAdjacencyRowsRun (sccAdjacencyRowsCfg (some .next) [] history queue [] [])
      (steinerUnarySccAdjacencyRowsHalted (sccAdjacencyRowsDivider::suffix) answer) ((9*size+20)*arcs.length+1) := by
  intro queue history answer size
  induction arcs generalizing seen with
  | nil =>
    have gate := sccAdjacencyRowsGate (sccAdjacencyRowsDivider::suffix) (encodeSteinerUnaryCutRowStream seen) true rfl
    change SccAdjacencyRowsRun
      (sccAdjacencyRowsCfg (some .next) [] (encodeSteinerUnaryCutRowStream seen) (sccAdjacencyRowsDivider::suffix) [] [])
      (sccAdjacencyRowsCfg none [] (encodeSteinerUnaryCutRowStream seen) (sccAdjacencyRowsDivider::suffix) [] [])
      ((9*size+20)*0+1)
    simpa only [Nat.mul_zero,Nat.zero_add,ite_true] using gate
  | cons edge later induction =>
    let arc := encodeSteinerUnaryCutRowStream [edge]
    let current := encodeSteinerUnaryCutRowStream seen
    let pending := encodeSteinerUnarySccAdjacencyRows later suffix
    let request := encodeSteinerUnarySccAdjacencyInsert edge seen []
    let nextSeen := steinerUnarySccAdjacencyInsertRows edge seen
    let nextSize := (encodeSteinerUnaryCutRowStream later).length+(encodeSteinerUnaryCutRowStream nextSeen).length
    have queueShape : queue = arc++pending := by
      simp only [queue,arc,pending,encodeSteinerUnarySccAdjacencyRows,sccAdjacencyRowsWordCons edge later,List.append_assoc]
    have gate := sccAdjacencyRowsGate (arc++pending) current false (sccAdjacencyRowsNotBoundary edge pending)
    have frame := sccAdjacencyRowsFrame edge current pending
    have added := sccAdjacencyRowsRunInsert edge seen pending
    have continued := induction nextSeen
    have step := sccAdjacencyRowsThen (sccAdjacencyRowsThen gate frame) added
    have run := sccAdjacencyRowsThen step continued
    have exactAnswer : encodeSteinerUnaryCutRowStream (insertListWithChecks later nextSeen).1 = answer :=
      congrArg encodeSteinerUnaryCutRowStream (sccAdjacencyRowsSourceStep edge later seen).symm
    rw [exactAnswer] at run
    rw [queueShape]
    have pack : size = arc.length+(encodeSteinerUnaryCutRowStream later).length+current.length := by
      simp only [size,history,arc,current,sccAdjacencyRowsWordCons edge later,List.length_append]
    have grows := sccAdjacencyRowsNextSize edge seen
    change (encodeSteinerUnaryCutRowStream nextSeen).length ≤ arc.length+current.length at grows
    have nextLe : nextSize ≤ size := by
      change (encodeSteinerUnaryCutRowStream later).length+(encodeSteinerUnaryCutRowStream nextSeen).length ≤ size
      omega
    have requestLength : request.length = arc.length+current.length+2 := by
      simp only [request,encodeSteinerUnarySccAdjacencyInsert,arc,current,List.length_append,List.length_cons,List.length_nil]
      omega
    have firstBound : 1+(2*arc.length+2*current.length+5)+steinerUnarySccAdjacencyInsertClock.eval request.length ≤
        9*size+20 := by
      simp only [steinerUnarySccAdjacencyInsertClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,requestLength]
      omega
    have restBound : (9*nextSize+20)*later.length+1 ≤ (9*size+20)*later.length+1 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 9 nextLe) 20)) 1
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 1+(2*arc.length+2*current.length+5)+steinerUnarySccAdjacencyInsertClock.eval request.length+
      ((9*nextSize+20)*later.length+1) ≤ (9*size+20)*(edge::later).length+1
    calc
      _ ≤ 9*size+20+((9*size+20)*later.length+1) := Nat.add_le_add firstBound restBound
      _ = _ := by rw [List.length_cons,Nat.mul_succ]; omega

private theorem sccAdjacencyRowsCount {n : ℕ} (arcs : List (Fin n × Fin n)) :
    arcs.length ≤ (encodeSteinerUnaryCutRowStream arcs).length := by
  induction arcs with
  | nil => exact Nat.zero_le _
  | cons edge later induction =>
    rw [sccAdjacencyRowsWordCons,List.length_append,sccAdjacencyRowsPairShape,List.length_append]
    simp only [sccAdjacencyRowsKey,List.length_append,List.length_replicate,List.length_cons]
    omega

/-- A quadratic bound charges one directed membership and frame construction per arc. -/
noncomputable def steinerUnarySccAdjacencyRowsClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  Polynomial.C 9*X^2+Polynomial.C 20*X+Polynomial.C 1

/-- Start inserting framed rows into the saved adjacency on tape seven. -/
def steinerUnarySccAdjacencyRowsStartFrom (pending seen : SccAdjacencyRowsWord) : SccAdjacencyRowsHost.Cfg :=
  sccAdjacencyRowsCfg (some .next) [] seen pending [] []

/-- Inserting rows extends the saved encoding by at most the length of the inserted stream. -/
theorem steinerUnarySccAdjacencyRowsFrom_length_le {n : ℕ} (arcs seen : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream (insertListWithChecks arcs seen).1).length≤
      (encodeSteinerUnaryCutRowStream arcs).length+(encodeSteinerUnaryCutRowStream seen).length := by
  induction arcs generalizing seen with
  | nil => simp [insertListWithChecks,encodeSteinerUnaryCutRowStream,encodeSteinerUnaryArcRows]
  | cons edge later ih =>
    rw [sccAdjacencyRowsSourceStep,sccAdjacencyRowsWordCons,List.length_append]
    have rest := ih (steinerUnarySccAdjacencyInsertRows edge seen)
    have inserted := sccAdjacencyRowsNextSize edge seen
    omega

/-- Insert new directed arcs into an arbitrary saved adjacency, preserving existing bytes and the suffix. -/
noncomputable def steinerUnarySccAdjacencyRowsMachine_run_from {n : ℕ} (arcs seen : List (Fin n × Fin n))
    (suffix : SccAdjacencyRowsWord) :
    let history := encodeSteinerUnaryCutRowStream seen
    let input := encodeSteinerUnarySccAdjacencyRows arcs suffix
    let answer := encodeSteinerUnaryCutRowStream (insertListWithChecks arcs seen).1
    let size := (encodeSteinerUnaryCutRowStream arcs).length+history.length
    SccAdjacencyRowsRun (steinerUnarySccAdjacencyRowsStartFrom input history)
      (steinerUnarySccAdjacencyRowsHalted (sccAdjacencyRowsDivider::suffix) answer)
      (steinerUnarySccAdjacencyRowsClock.eval size) := by
  intro history input answer size
  have loop := sccAdjacencyRowsLoop arcs seen suffix
  refine ⟨loop.toEvalsTo,loop.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccAdjacencyRowsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  have count : arcs.length≤size := (sccAdjacencyRowsCount arcs).trans (Nat.le_add_right _ _)
  calc
    (9*size+20)*arcs.length+1 ≤ (9*size+20)*size+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ count) 1
    _ = _ := by ring

/-- Deduplicate the framed adjacency and retain the following data, with the directed source insertion order. -/
noncomputable def steinerUnarySccAdjacencyRowsMachine_run {n : ℕ} (arcs : List (Fin n × Fin n))
    (suffix : SccAdjacencyRowsWord) :
    let input := encodeSteinerUnarySccAdjacencyRows arcs suffix
    let size := (encodeSteinerUnaryCutRowStream arcs).length
    SccAdjacencyRowsRun (initList steinerUnarySccAdjacencyRowsMachine input)
      (steinerUnarySccAdjacencyRowsHalted (sccAdjacencyRowsDivider::suffix) (steinerUnarySccAdjacencyRowsAnswer arcs))
      (steinerUnarySccAdjacencyRowsClock.eval size) := by
  intro input size
  have start : initList SccAdjacencyRowsHost input = steinerUnarySccAdjacencyRowsStartFrom input [] := by
    apply congrArg (fun tapes : SccAdjacencyRowsTapes => (⟨some .next,sccAdjacencyRowsInitial,tapes⟩ : SccAdjacencyRowsHost.Cfg))
    funext i
    fin_cases i <;> rfl
  rw [start]
  simpa only [steinerUnarySccAdjacencyRowsAnswer,show encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n))=[] from rfl,
    List.length_nil,Nat.add_zero] using steinerUnarySccAdjacencyRowsMachine_run_from arcs [] suffix

end OnlineReachabilityPreservers
