import OnlineReachabilityPreservers.SteinerUnaryThinCacheSamplesMachine
import OnlineReachabilityPreservers.SteinerUnaryLateGraphDimensionMachine

/-! Recover the original vertex count and the number of canonical arcs from the live cache. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinGraphFieldsSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinGraphFieldsWord := List ThinGraphFieldsSymbol
private abbrev ThinGraphFieldsPorts := Fin 7
private instance : Fintype ThinGraphFieldsSymbol := steinerUnaryThinCacheSamplesMachine.Γk₀Fin
private instance : DecidableEq ThinGraphFieldsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinGraphFieldsTally : ThinGraphFieldsSymbol := steinerGraphSeedWordSymbol (some true)
private def thinGraphFieldsEnd : ThinGraphFieldsSymbol := steinerGraphSeedWordSymbol none
private abbrev thinGraphFieldsCount (n : ℕ) : ThinGraphFieldsWord := List.replicate n thinGraphFieldsTally
private def thinGraphFieldsKey (n : ℕ) : ThinGraphFieldsWord := thinGraphFieldsCount n++[thinGraphFieldsEnd]

private inductive ThinGraphFieldsLabel where
  | graph | dimension | restore | keys (second : Bool)
  deriving Fintype

private abbrev ThinGraphFieldsRegister := Option ThinGraphFieldsSymbol
private abbrev ThinGraphFieldsCode := StackMachineTag.Program ThinGraphFieldsPorts ThinGraphFieldsSymbol
  ThinGraphFieldsLabel ThinGraphFieldsRegister
private def thinGraphFieldsNext (target : ThinGraphFieldsLabel) : ThinGraphFieldsCode :=
  load (fun _ => none) (goto fun _ => target)

private def thinGraphFieldsMove (graph : Bool) : StackPrefixMove ThinGraphFieldsPorts ThinGraphFieldsSymbol
    ThinGraphFieldsLabel ThinGraphFieldsRegister where
  source := 0
  destination := 3
  apart := by decide
  delimiter := none
  insert := []
  again := if graph then .graph else .restore
  after := some (if graph then .dimension else .keys false)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinGraphFieldsProgram : ThinGraphFieldsLabel → ThinGraphFieldsCode
  | .graph => (thinGraphFieldsMove true).code
  | .dimension => peek 3 (fun _ seen => seen) <|
      branch (fun seen => seen == some thinGraphFieldsTally)
        (pop 3 (fun _ seen => seen) <| push 0 (fun _ => thinGraphFieldsTally) <|
          push 5 (fun _ => thinGraphFieldsTally) (thinGraphFieldsNext .dimension))
        (thinGraphFieldsNext .restore)
  | .restore => (thinGraphFieldsMove false).code
  | .keys second => pop 1 (fun _ seen => seen) <|
      branch Option.isSome
        (push 4 (fun seen => seen.getD thinGraphFieldsEnd) <|
          branch (fun seen => decide (seen = some thinGraphFieldsEnd))
            (if second then push 6 (fun _ => thinGraphFieldsTally) (thinGraphFieldsNext (.keys false))
              else thinGraphFieldsNext (.keys true))
            (thinGraphFieldsNext (.keys second)))
        (load (fun _ => none) halt)

/-- Restore the original graph and canonical keys, with unary counts on separate stacks. -/
abbrev steinerUnaryThinGraphFieldsMachine : FinTM2 where
  K := ThinGraphFieldsPorts
  k₀ := 0
  k₁ := 4
  Γ _ := ThinGraphFieldsSymbol
  Λ := ThinGraphFieldsLabel
  σ := ThinGraphFieldsRegister
  main := .graph
  initialState := none
  m := thinGraphFieldsProgram

private abbrev ThinGraphFieldsHost := steinerUnaryThinGraphFieldsMachine
private structure ThinGraphFieldsTapes where
  scratch : ThinGraphFieldsWord := []
  reverseKeys : ThinGraphFieldsWord := []
  carried : ThinGraphFieldsWord
  graph : ThinGraphFieldsWord := []
  keys : ThinGraphFieldsWord := []
  vertices : ThinGraphFieldsWord := []
  arcs : ThinGraphFieldsWord := []

private def thinGraphFieldsTapes (fields : ThinGraphFieldsTapes) : ThinGraphFieldsPorts → ThinGraphFieldsWord :=
  ![fields.scratch,fields.reverseKeys,fields.carried,fields.graph,fields.keys,fields.vertices,fields.arcs]
private def thinGraphFieldsCfg (label : Option ThinGraphFieldsLabel) (fields : ThinGraphFieldsTapes) : ThinGraphFieldsHost.Cfg :=
  ⟨label,none,thinGraphFieldsTapes fields⟩
private abbrev ThinGraphFieldsRun (first last : ThinGraphFieldsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinGraphFieldsHost.step first (some last) ticks

/-- Begin with separate byte-reversed cache words and an untouched continuation. -/
def steinerUnaryThinGraphFieldsStart (graph keys continuation : ThinGraphFieldsWord) : ThinGraphFieldsHost.Cfg :=
  thinGraphFieldsCfg (some .graph) {scratch := graph,reverseKeys := keys,carried := continuation}

/-- The graph and both endpoint keys keep their original order. The counts describe vertices and distinct arcs. -/
def steinerUnaryThinGraphFieldsHalted (graph keys continuation : ThinGraphFieldsWord) (n m : ℕ) : ThinGraphFieldsHost.Cfg :=
  thinGraphFieldsCfg none {graph,keys,carried := continuation,vertices := thinGraphFieldsCount n,arcs := thinGraphFieldsCount m}

private def thinGraphFieldsThen {first middle last : ThinGraphFieldsHost.Cfg} {x y : ℕ}
    (before : ThinGraphFieldsRun first middle x) (after : ThinGraphFieldsRun middle last y) : ThinGraphFieldsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinGraphFieldsSetScratch (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 0 word=thinGraphFieldsTapes {f with scratch := word} := by
  funext slot
  fin_cases slot <;> rfl
private theorem thinGraphFieldsSetReverse (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 1 word=thinGraphFieldsTapes {f with reverseKeys := word} := by
  funext slot
  fin_cases slot <;> rfl
private theorem thinGraphFieldsSetGraph (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 3 word=thinGraphFieldsTapes {f with graph := word} := by
  funext slot
  fin_cases slot <;> rfl
private theorem thinGraphFieldsSetKeys (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 4 word=thinGraphFieldsTapes {f with keys := word} := by
  funext slot
  fin_cases slot <;> rfl
private theorem thinGraphFieldsSetVertices (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 5 word=thinGraphFieldsTapes {f with vertices := word} := by
  funext slot
  fin_cases slot <;> rfl
private theorem thinGraphFieldsSetArcs (f : ThinGraphFieldsTapes) (word : ThinGraphFieldsWord) :
    Function.update (thinGraphFieldsTapes f) 6 word=thinGraphFieldsTapes {f with arcs := word} := by
  funext slot
  fin_cases slot <;> rfl

private def thinGraphFieldsReverseGraph (graph : Bool) (word : ThinGraphFieldsWord) (f : ThinGraphFieldsTapes) :
    ThinGraphFieldsRun (thinGraphFieldsCfg (some (if graph then .graph else .restore)) {f with scratch := word.reverse})
      (thinGraphFieldsCfg (some (if graph then .dimension else .keys false)) {f with scratch := [],graph := word++f.graph})
      (word.length+1) := by
  let start : ThinGraphFieldsTapes := {f with scratch := word.reverse}
  have on : thinGraphFieldsProgram (thinGraphFieldsMove graph).again=(thinGraphFieldsMove graph).code := by
    cases graph <;> rfl
  have run := (thinGraphFieldsMove graph).runAll on word.reverse (thinGraphFieldsTapes start) rfl rfl
  change ThinGraphFieldsRun _ ⟨some (if graph then .dimension else .keys false),none,
    Function.update (Function.update (thinGraphFieldsTapes start) 3 ([]++word.reverse.reverse++f.graph)) 0 []⟩
    (word.reverse.length+1) at run
  simpa only [start,List.nil_append,List.reverse_reverse,List.length_reverse,thinGraphFieldsSetGraph,
    thinGraphFieldsSetScratch,thinGraphFieldsCfg,thinGraphFieldsMove] using run

private theorem thinGraphFieldsMore (n : ℕ) (tail : ThinGraphFieldsWord) :
    thinGraphFieldsCount n++thinGraphFieldsTally::tail=thinGraphFieldsCount (n+1)++tail := by
  simp only [thinGraphFieldsCount,List.replicate_succ',List.append_assoc,List.singleton_append]

private def thinGraphFieldsDimension (count : ℕ) (afterHeader : ThinGraphFieldsWord) (f : ThinGraphFieldsTapes) :
    ThinGraphFieldsRun
      (thinGraphFieldsCfg (some .dimension) {f with graph := thinGraphFieldsCount count++thinGraphFieldsEnd::afterHeader})
      (thinGraphFieldsCfg (some .restore) {f with
        graph := thinGraphFieldsEnd::afterHeader
        scratch := thinGraphFieldsCount count++f.scratch
        vertices := thinGraphFieldsCount count++f.vertices})
      (count+1) := by
  induction count generalizing f with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Nat.zero_add]
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  | succ count ih =>
    let tail := thinGraphFieldsCount count++thinGraphFieldsEnd::afterHeader
    let before := {f with graph := thinGraphFieldsTally::tail}
    let after := {f with scratch := thinGraphFieldsTally::f.scratch,vertices := thinGraphFieldsTally::f.vertices}
    have one : ThinGraphFieldsRun (thinGraphFieldsCfg (some .dimension) before)
        (thinGraphFieldsCfg (some .dimension) {after with graph := tail}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .dimension,none,Function.update (Function.update (Function.update
        (thinGraphFieldsTapes before) 3 tail) 0 (thinGraphFieldsTally::f.scratch))
        5 (thinGraphFieldsTally::f.vertices)⟩ : ThinGraphFieldsHost.Cfg)=_
      rw [thinGraphFieldsSetGraph,thinGraphFieldsSetScratch,thinGraphFieldsSetVertices]
      rfl
    have run := thinGraphFieldsThen one (ih after)
    simpa only [before,after,tail,thinGraphFieldsMore,thinGraphFieldsCount,List.replicate_succ,List.cons_append,
      Nat.add_comm] using run

private def thinGraphFieldsKeyTick (second : Bool) (symbol : ThinGraphFieldsSymbol) (f : ThinGraphFieldsTapes) :
    ThinGraphFieldsRun (thinGraphFieldsCfg (some (.keys second)) {f with reverseKeys := symbol::f.reverseKeys})
      (thinGraphFieldsCfg (some (.keys (if symbol=thinGraphFieldsEnd then !second else second)))
        {f with keys := symbol::f.keys,arcs := if symbol=thinGraphFieldsEnd ∧ second=true then
          thinGraphFieldsTally::f.arcs else f.arcs}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinGraphFieldsProgram (.keys second)) none
    (thinGraphFieldsTapes {f with reverseKeys := symbol::f.reverseKeys}))=_
  have readKeys (fields : ThinGraphFieldsTapes) : thinGraphFieldsTapes fields 1=fields.reverseKeys := rfl
  have readOutput (fields : ThinGraphFieldsTapes) : thinGraphFieldsTapes fields 4=fields.keys := rfl
  have readArcs (fields : ThinGraphFieldsTapes) : thinGraphFieldsTapes fields 6=fields.arcs := rfl
  cases second <;> by_cases endOfKey : symbol=thinGraphFieldsEnd <;>
    simp [thinGraphFieldsProgram,thinGraphFieldsNext,thinGraphFieldsCfg,thinGraphFieldsSetReverse,
      thinGraphFieldsSetKeys,thinGraphFieldsSetArcs,readKeys,readOutput,readArcs,endOfKey] <;> rfl

private def thinGraphFieldsKeyTallies (second : Bool) (count : ℕ) (f : ThinGraphFieldsTapes) :
    ThinGraphFieldsRun (thinGraphFieldsCfg (some (.keys second)) {f with reverseKeys := thinGraphFieldsCount count++f.reverseKeys})
      (thinGraphFieldsCfg (some (.keys second)) {f with keys := thinGraphFieldsCount count++f.keys}) count := by
  have apart : thinGraphFieldsTally≠thinGraphFieldsEnd := by decide
  induction count generalizing f with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ count ih =>
    have first := thinGraphFieldsKeyTick second thinGraphFieldsTally
      {f with reverseKeys := thinGraphFieldsCount count++f.reverseKeys}
    simp only [apart,ite_false,false_and] at first
    have run := thinGraphFieldsThen first (ih {f with keys := thinGraphFieldsTally::f.keys})
    simpa only [thinGraphFieldsMore,thinGraphFieldsCount,List.replicate_succ,List.cons_append,Nat.add_comm] using run

private def thinGraphFieldsOneRow (source target : ℕ) (f : ThinGraphFieldsTapes) :
    let word := thinGraphFieldsKey source++thinGraphFieldsKey target
    ThinGraphFieldsRun (thinGraphFieldsCfg (some (.keys false)) {f with reverseKeys := word.reverse++f.reverseKeys})
      (thinGraphFieldsCfg (some (.keys false)) {f with keys := word++f.keys,arcs := thinGraphFieldsTally::f.arcs})
      word.length := by
  intro word
  let tail := thinGraphFieldsCount source++f.reverseKeys
  let middle := thinGraphFieldsEnd::tail
  let targetWord := thinGraphFieldsCount target++middle
  have first := thinGraphFieldsKeyTick false thinGraphFieldsEnd {f with reverseKeys := targetWord}
  have targetRun := thinGraphFieldsKeyTallies true target {f with reverseKeys := middle,keys := thinGraphFieldsEnd::f.keys}
  have second := thinGraphFieldsKeyTick true thinGraphFieldsEnd {f with
    reverseKeys := tail
    keys := thinGraphFieldsCount target++thinGraphFieldsEnd::f.keys}
  have sourceRun := thinGraphFieldsKeyTallies false source {f with
    keys := thinGraphFieldsEnd::(thinGraphFieldsCount target++thinGraphFieldsEnd::f.keys),arcs := thinGraphFieldsTally::f.arcs}
  simp only [ite_true,Bool.not_false,Bool.not_true,Bool.false_eq_true,and_false,ite_false,and_true] at first second
  have run := thinGraphFieldsThen (thinGraphFieldsThen (thinGraphFieldsThen first targetRun) second) sourceRun
  have cost : 1+target+1+source=word.length := by
    simp only [word,thinGraphFieldsKey,List.length_append,List.length_replicate,List.length_singleton]
    omega
  rw [← cost]
  simpa only [word,thinGraphFieldsKey,thinGraphFieldsCount,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append,targetWord,middle,tail] using run

private theorem thinGraphFieldsKeyRowsAppend {n : ℕ} (first last : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (first++last)=encodeSteinerUnaryCutRowStream first++encodeSteinerUnaryCutRowStream last := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem thinGraphFieldsKeyRow {n : ℕ} (row : Fin n × Fin n) :
    encodeSteinerUnaryCutRowStream [row]=thinGraphFieldsKey row.1.val++thinGraphFieldsKey row.2.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows []=[] from rfl,List.map_append,List.map_replicate,thinGraphFieldsKey,
    thinGraphFieldsCount,thinGraphFieldsTally,thinGraphFieldsEnd,List.append_assoc,List.singleton_append]

private def thinGraphFieldsCountRows {n : ℕ} (rows : List (Fin n × Fin n)) (f : ThinGraphFieldsTapes) :
    let word := encodeSteinerUnaryCutRowStream rows
    ThinGraphFieldsRun (thinGraphFieldsCfg (some (.keys false)) {f with reverseKeys := word.reverse++f.reverseKeys})
      (thinGraphFieldsCfg (some (.keys false)) {f with
        keys := word++f.keys
        arcs := thinGraphFieldsCount rows.length++f.arcs}) word.length := by
  induction rows using List.reverseRecOn generalizing f with
  | nil => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | append_singleton rows row ih =>
    let prior := encodeSteinerUnaryCutRowStream rows
    let last := thinGraphFieldsKey row.1.val++thinGraphFieldsKey row.2.val
    have one := thinGraphFieldsOneRow row.1.val row.2.val {f with reverseKeys := prior.reverse++f.reverseKeys}
    have more := ih {f with keys := last++f.keys,arcs := thinGraphFieldsTally::f.arcs}
    have all := thinGraphFieldsThen one more
    simp only [thinGraphFieldsKeyRowsAppend,thinGraphFieldsKeyRow,List.reverse_append,List.append_assoc,
      List.length_append,List.length_singleton,List.replicate_succ']
    simpa only [prior,last,thinGraphFieldsCount,List.reverse_append,List.length_append,List.append_assoc,
      Nat.add_comm,List.singleton_append] using all

/-- All original graph symbols and canonical keys are used, while the continuation is never read. -/
def steinerUnaryThinGraphFieldsTime (graph keys : ThinGraphFieldsWord) (n : ℕ) : ℕ := graph.length+keys.length+2*n+4

/-- Restore the two live cache words and read the exact original cardinalities. -/
noncomputable def steinerUnaryThinGraphFieldsMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (continuation : ThinGraphFieldsWord) :
    let original := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinGraphFieldsRun (steinerUnaryThinGraphFieldsStart original.reverse keys.reverse continuation)
      (steinerUnaryThinGraphFieldsHalted original keys continuation n graph.toFinset.card)
      (steinerUnaryThinGraphFieldsTime original keys n) := by
  intro original keys
  let rows := (encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol
  let fields : ThinGraphFieldsTapes := {reverseKeys := keys.reverse,carried := continuation}
  have shaped : original=thinGraphFieldsCount n++thinGraphFieldsEnd::rows := steinerUnaryOriginalLateGraph_dimension_and_rows graph
  have graphRun := thinGraphFieldsReverseGraph true original fields
  rw [show fields.graph=[] from rfl,List.append_nil,shaped] at graphRun
  have dimensions := thinGraphFieldsDimension n rows fields
  simp only [fields,List.append_nil] at dimensions
  have restore := thinGraphFieldsReverseGraph false (thinGraphFieldsCount n)
    {fields with graph := thinGraphFieldsEnd::rows,vertices := thinGraphFieldsCount n}
  rw [List.reverse_replicate,List.length_replicate,← shaped] at restore
  have count := thinGraphFieldsCountRows (steinerPresentArcQueries graph.toFinset)
    {fields with reverseKeys := [],graph := original,vertices := thinGraphFieldsCount n}
  simp only [fields,List.append_nil,steinerPresentArcQueries_length] at count
  let final : ThinGraphFieldsTapes := {
    carried := continuation
    graph := original
    keys := keys
    vertices := thinGraphFieldsCount n
    arcs := thinGraphFieldsCount graph.toFinset.card}
  let halted := steinerUnaryThinGraphFieldsHalted original keys continuation n graph.toFinset.card
  have stop : ThinGraphFieldsRun
      (thinGraphFieldsCfg (some (.keys false)) final) halted 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,none,Function.update (thinGraphFieldsTapes final) 1 []⟩ : ThinGraphFieldsHost.Cfg)=_
    rw [thinGraphFieldsSetReverse]
    rfl
  have all := thinGraphFieldsThen (thinGraphFieldsThen (thinGraphFieldsThen (thinGraphFieldsThen graphRun dimensions) restore) count) stop
  rw [← shaped] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change original.length+1+(n+1)+(n+1)+keys.length+1 ≤ steinerUnaryThinGraphFieldsTime original keys n
  unfold steinerUnaryThinGraphFieldsTime
  omega

/-- The actual bare keys exported by the cache furnish the arc-count input. -/
noncomputable def steinerUnaryThinGraphFieldsMachine_cache {n : ℕ} (graph : List (Fin n × Fin n))
    (records : Fin graph.toFinset.card → Fin graph.toFinset.card × ℕ) (continuation : ThinGraphFieldsWord) :
    let original := steinerUnaryOriginalLateGraph graph
    let keys := steinerUnaryThinCacheSamplesKeys (steinerUnaryCanonicalArcSeedPairRequest graph.toFinset records)
    ThinGraphFieldsRun (steinerUnaryThinGraphFieldsStart original.reverse keys.reverse continuation)
      (steinerUnaryThinGraphFieldsHalted original keys continuation n graph.toFinset.card)
      (steinerUnaryThinGraphFieldsTime original keys n) := by
  dsimp only
  rw [steinerUnaryThinCacheSamplesKeys_canonical]
  exact steinerUnaryThinGraphFieldsMachine_run graph continuation

theorem steinerUnaryThinGraphFieldsStart_stk (graph keys continuation : ThinGraphFieldsWord) :
    (steinerUnaryThinGraphFieldsStart graph keys continuation).stk=![graph,keys,continuation,[],[],[],[]] := rfl

theorem steinerUnaryThinGraphFieldsHalted_stk (graph keys continuation : ThinGraphFieldsWord) (n m : ℕ) :
    (steinerUnaryThinGraphFieldsHalted graph keys continuation n m).stk=
      ![[],[],continuation,graph,keys,thinGraphFieldsCount n,thinGraphFieldsCount m] := rfl

end OnlineReachabilityPreservers
