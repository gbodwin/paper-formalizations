import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCanonicalRoundMachine

/-! Test the last demand in the current expanded rounding graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundServiceSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RoundServicePath := steinerUnaryGraphShortestPathMachine

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RoundServiceSymbol := steinerUnaryForestNormalizeRoundMachine.Γk₀Fin
private instance : Fintype RoundServicePath.Λ := RoundServicePath.ΛFin
private instance : Fintype RoundServicePath.σ := RoundServicePath.σFin

private def roundServiceBoundary : RoundServiceSymbol := Sum.inl ()
private def roundServiceFinished : RoundServiceSymbol := Sum.inr (Sum.inr (Sum.inl (some .finished)))
private def roundServicePathWire (token : SteinerGraphSeedStartSymbol) : RoundServiceSymbol := Sum.inr (Sum.inl token)
private def roundServiceGraphWire (token : SteinerUnaryCappedRowsSymbol) : RoundServiceSymbol :=
  roundServicePathWire (Sum.inr (Sum.inr token))
private def roundServiceKeys {n : ℕ} (source target : Fin n) : List RoundServiceSymbol :=
  (encodeSteinerUnaryRoundPriorVector [target.val,source.val]).map roundServiceGraphWire
private def roundServiceGraph {n : ℕ} (arcs : Arcs (Fin n)) : List RoundServiceSymbol :=
  (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries arcs)).map roundServiceGraphWire

/-- The host reads the last demand and any exact canonical-round reply. -/
def encodeSteinerForestCanonicalRoundService {n : ℕ} (source target : Fin n) (reply : List RoundServiceSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  roundServiceKeys source target++roundServiceBoundary::reply

/-- A completed graph has a Boolean service marker before its unchanged round reply. -/
def steinerForestCanonicalRoundServiceFlag (served : Bool) : SteinerForestScheduledLegEndpointSymbol :=
  roundServicePathWire (Sum.inr (Sum.inl served))

def steinerForestCanonicalRoundServiceAnswer {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestCanonicalRoundServiceFlag (decide (source ∈ reaches G target))::steinerForestCanonicalRoundGraphWord G

/-- The native service marker triggers fallback exactly on the paper's current-round miss. -/
theorem steinerForestCanonicalRoundServiceAnswer_miss {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (arrivals : List (Fin n × Fin n)) (samples : EarlyRoundSample G h) (source target : Fin n)
    (last : arrivals.getLast? = some (source,target)) :
    (steinerForestCanonicalRoundServiceAnswer (expandHeightForest G (earlyMetricAt G h arrivals samples)) source target).head? =
      some (steinerForestCanonicalRoundServiceFlag false) ↔ earlyRoundMiss G h arrivals samples := by
  simp only [steinerForestCanonicalRoundServiceAnswer,List.head?_cons,Option.some.injEq,steinerForestCanonicalRoundServiceFlag,
    roundServicePathWire,Sum.inr.injEq,Sum.inl.injEq,decide_eq_false_iff_not,earlyRoundMiss,last]

private theorem roundServiceCanonicalArcSet {n : ℕ} (G : Arcs (Fin n)) :
    (steinerPresentArcQueries G).toFinset = G := by
  ext arc
  simp only [List.mem_toFinset,steinerPresentArcQueries_mem]

private theorem roundServicePathFlag {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    (!(steinerUnaryGraphShortestPathAnswer (steinerPresentArcQueries G) source target).isEmpty) =
      decide (source ∈ reaches G target) := by
  have shape := steinerUnaryGraphShortestPathAnswer_spec (steinerPresentArcQueries G) source target
  dsimp only at shape
  rw [roundServiceCanonicalArcSet] at shape
  rcases shape with ⟨empty,miss⟩ | ⟨path,answer,walk,_,_⟩
  · simp only [empty,List.isEmpty_nil,Bool.not_true,decide_eq_false (mt mem_reaches.mp miss)]
  · simp only [answer,encodeSteinerUnaryScoredPathAnswer,List.isEmpty_cons,Bool.not_false,
      decide_eq_true (mem_reaches.mpr walk.1.reachable)]

private inductive CanonicalRoundServiceMove where
  | saveKeys | feedGraph | feedKeys
  deriving DecidableEq
private instance : Fintype CanonicalRoundServiceMove where
  elems := {.saveKeys,.feedGraph,.feedKeys}
  complete move := by cases move <;> decide

private inductive CanonicalRoundServiceLabel where
  | move (part : CanonicalRoundServiceMove)
  | inspect | copyGraph | restoreGraph | inspectPath | clearKeys
  | path (label : RoundServicePath.Λ)
  | clearPath (served : Bool)
  deriving Fintype

private abbrev RoundServiceRegister := Option RoundServiceSymbol × RoundServicePath.σ
private abbrev RoundServiceCode := StackMachineTag.Program (Fin 35) RoundServiceSymbol CanonicalRoundServiceLabel RoundServiceRegister
private def roundServiceRegister (seen : Option RoundServiceSymbol) : RoundServiceRegister :=
  (seen,RoundServicePath.initialState)
private def roundServiceInitial := roundServiceRegister none
private def roundServicePathEntry : CanonicalRoundServiceLabel := .path RoundServicePath.main
private def roundServicePathSlots : Fin 32 ↪ Fin 35 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 35) 34).toEmbedding

private def roundServiceTag : StackMachineTag SteinerGraphSeedStartSymbol RoundServiceSymbol
    RoundServicePath.Λ CanonicalRoundServiceLabel RoundServicePath.σ RoundServiceRegister where
  writeSymbol := roundServicePathWire
  readSymbol
    | .inr (.inl token) => some token
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundServiceTransfer (source destination : Fin 35) (apart : source ≠ destination)
    (stop : Option RoundServiceSymbol) (part : CanonicalRoundServiceMove) (after : CanonicalRoundServiceLabel) :
    StackPrefixMove (Fin 35) RoundServiceSymbol CanonicalRoundServiceLabel RoundServiceRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := .move part
  after := some after
  initial := roundServiceInitial
  record := roundServiceRegister
  read := Prod.fst
  read_record _ := rfl

private def roundServicePart : CanonicalRoundServiceMove →
    StackPrefixMove (Fin 35) RoundServiceSymbol CanonicalRoundServiceLabel RoundServiceRegister
  | .saveKeys => roundServiceTransfer 0 32 (by decide) (some roundServiceBoundary) .saveKeys .inspect
  | .feedGraph => roundServiceTransfer 33 5 (by decide) none .feedGraph (.move .feedKeys)
  | .feedKeys => roundServiceTransfer 32 5 (by decide) none .feedKeys roundServicePathEntry

private def roundServiceCopy : StackWordCopy (Fin 35) RoundServiceSymbol CanonicalRoundServiceLabel RoundServiceRegister where
  source := 0
  scratch := 34
  destination := 33
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyGraph
  restore := .restoreGraph
  after := some (.move .feedGraph)
  initial := roundServiceInitial
  record := roundServiceRegister
  read := Prod.fst
  read_record _ := rfl

private def roundServiceNext (label : CanonicalRoundServiceLabel) : RoundServiceCode :=
  load (fun _ => roundServiceInitial) (goto fun _ => label)
private def roundServiceHalt : RoundServiceCode := load (fun _ => roundServiceInitial) halt

private def roundServiceDrain (slot : Fin 35) (again : CanonicalRoundServiceLabel) (done : RoundServiceCode) : RoundServiceCode :=
  pop slot (fun _ => roundServiceRegister) <|
    branch (fun r => r.1.isSome) (roundServiceNext again) done

private def roundServiceProgram : CanonicalRoundServiceLabel → RoundServiceCode
  | .move part => (roundServicePart part).code
  | .inspect => peek 0 (fun _ => roundServiceRegister) <|
      branch (fun r => decide (r.1 = some roundServiceFinished))
        (pop 0 (fun _ => roundServiceRegister) (roundServiceNext .copyGraph))
        (roundServiceNext .clearKeys)
  | .copyGraph => roundServiceCopy.scanCode
  | .restoreGraph => roundServiceCopy.restorePart.code
  | .path label => StackIndexEmbedding.statement roundServicePathSlots
      (roundServiceTag.returningStatement .inspectPath (RoundServicePath.m label))
  | .inspectPath => peek 34 (fun _ => roundServiceRegister) <|
      branch (fun r => r.1.isSome) (roundServiceNext (.clearPath true)) (roundServiceNext (.clearPath false))
  | .clearKeys => roundServiceDrain 32 .clearKeys roundServiceHalt
  | .clearPath served => roundServiceDrain 34 (.clearPath served) <|
      push 0 (fun _ => roundServiceFinished) <|
        push 0 (fun _ => steinerForestCanonicalRoundServiceFlag served) roundServiceHalt

/-- Check service in the just-rounded graph, preserving the graph or the exact shortage reply. -/
abbrev steinerUnaryForestCanonicalRoundServiceMachine : FinTM2 where
  K := Fin 35
  k₀ := 0
  k₁ := 0
  Γ _ := RoundServiceSymbol
  Λ := CanonicalRoundServiceLabel
  σ := RoundServiceRegister
  m := roundServiceProgram
  main := .move .saveKeys
  initialState := roundServiceInitial

private abbrev RoundServiceHost := steinerUnaryForestCanonicalRoundServiceMachine
private noncomputable def roundServicePathClock := steinerUnaryGraphShortestPathMachine_polytime.time

/-- The time includes erasing the native shortest-route output after testing for its presence. -/
noncomputable def steinerUnaryForestCanonicalRoundServiceClock : Polynomial ℕ :=
  Polynomial.C (steinerFinTM2PushBound RoundServicePath+1)*roundServicePathClock+Polynomial.C 4*Polynomial.X

private def roundServiceTapes (fields : List (Fin 35 × List RoundServiceSymbol)) :
    Fin 35 → List RoundServiceSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def roundServiceCfg (label : Option CanonicalRoundServiceLabel) (fields : List (Fin 35 × List RoundServiceSymbol)) :
    RoundServiceHost.Cfg :=
  ⟨label,roundServiceInitial,roundServiceTapes fields⟩

private abbrev RoundServiceRun (a b : RoundServiceHost.Cfg) (time : ℕ) :=
  EvalsToInTime RoundServiceHost.step a (some b) time

private def roundServiceThen {a b c : RoundServiceHost.Cfg} {x y : ℕ}
    (first : RoundServiceRun a b x) (second : RoundServiceRun b c y) : RoundServiceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundServiceTick {a b : RoundServiceHost.Cfg} (one : RoundServiceHost.step a = some b) :
    RoundServiceRun a b 1 :=
  ⟨⟨1,one⟩,le_rfl⟩

private theorem roundServiceSingleton (label : Option CanonicalRoundServiceLabel) (word : List RoundServiceSymbol) :
    roundServiceCfg label [(0,word)] = ⟨label,roundServiceInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label roundServiceInitial)
  exact funext fun slot => Function.update_apply (fun _ : Fin 35 => []) 0 word slot

private theorem roundServiceSetVacant (tapes : Fin 35 → List RoundServiceSymbol) (slot : Fin 35)
    (vacant : tapes slot = []) : Function.update tapes slot [] = tapes :=
  (congrArg (Function.update tapes slot) vacant.symm).trans (Function.update_eq_self _ _)

private def roundServiceSaveRun {n : ℕ} (source target : Fin n) (reply : List RoundServiceSymbol) :
    let keys := roundServiceKeys source target
    RoundServiceRun (roundServiceCfg (some (.move .saveKeys)) [(0,encodeSteinerForestCanonicalRoundService source target reply)])
      (roundServiceCfg (some .inspect) [(0,reply),(32,keys.reverse)]) (keys.length+1) := by
  let keys := roundServiceKeys source target
  let input := encodeSteinerForestCanonicalRoundService source target reply
  let part := roundServicePart .saveKeys
  let tapes := roundServiceTapes [(0,input)]
  have allowed (token : RoundServiceSymbol) (present : token ∈ keys) : part.accept (some token) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := part.run (host := roundServiceProgram) rfl keys (roundServiceBoundary::reply) tapes rfl allowed rfl
  have after : part.afterTapes keys (roundServiceBoundary::reply) tapes =
      roundServiceTapes [(0,reply),(32,keys.reverse)] := by
    change Function.update (Function.update tapes 32 ([]++keys.reverse++[])) 0 reply = _
    simp only [tapes,roundServiceTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,
      Function.update_comm (by decide : (32 : Fin 35) ≠ 0),Function.update_idem]
  rwa [after] at run

private def roundServiceInspectFinished (keys graph : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some .inspect) [(0,roundServiceFinished::graph),(32,keys)])
      (roundServiceCfg (some .copyGraph) [(0,graph),(32,keys)]) 1 := by
  apply roundServiceTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some CanonicalRoundServiceLabel.copyGraph) roundServiceInitial)
  simp only [roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_idem,Function.update_self,List.tail_cons]

private def roundServiceInspectShort (keys reply : List RoundServiceSymbol)
    (short : reply.head? ≠ some roundServiceFinished) :
    RoundServiceRun (roundServiceCfg (some .inspect) [(0,reply),(32,keys)])
      (roundServiceCfg (some .clearKeys) [(0,reply),(32,keys)]) 1 := by
  apply roundServiceTick
  change some (TM2.stepAux (roundServiceProgram .inspect) roundServiceInitial (roundServiceTapes [(0,reply),(32,keys)])) = _
  have no : decide (reply.head? = some roundServiceFinished) = false := decide_eq_false short
  simp only [roundServiceProgram,TM2.stepAux,roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_self,
    roundServiceRegister,no,Bool.cond_false]
  rfl

private def roundServiceCopyRun (graph keys : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some .copyGraph) [(0,graph),(32,keys)])
      (roundServiceCfg (some (.move .feedGraph)) [(33,graph.reverse),(0,graph),(32,keys)]) (2*graph.length+2) := by
  have run := roundServiceCopy.run (host := roundServiceProgram) rfl rfl graph
    (roundServiceTapes [(0,graph),(32,keys)]) rfl rfl
  change RoundServiceRun (roundServiceCfg (some .copyGraph) [(0,graph),(32,keys)])
    (roundServiceCfg (some (.move .feedGraph)) [(33,graph.reverse++[]),(0,graph),(32,keys)]) (2*graph.length+2) at run
  rwa [List.append_nil] at run

private def roundServiceFeedRun (graph keys : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some (.move .feedGraph)) [(33,graph.reverse),(0,graph),(32,keys.reverse)])
      (roundServiceCfg (some roundServicePathEntry) [(5,keys++graph),(0,graph)]) (graph.length+keys.length+2) := by
  let initial := roundServiceTapes [(33,graph.reverse),(0,graph),(32,keys.reverse)]
  let middle := roundServiceTapes [(5,graph),(0,graph),(32,keys.reverse)]
  let feedGraph := roundServicePart .feedGraph
  let feedKeys := roundServicePart .feedKeys
  have first := feedGraph.runAll (host := roundServiceProgram) rfl graph.reverse initial rfl rfl
  have fedGraph : feedGraph.afterTapes graph.reverse [] initial = middle := by
    change Function.update (Function.update initial 5 ([]++graph.reverse.reverse++[])) 33 [] = _
    simp only [initial,middle,roundServiceTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,
      List.reverse_reverse,Function.update_comm (show (5 : Fin 35) ≠ 33 by decide),Function.update_idem]
    exact congrArg (fun tapes : Fin 35 → List RoundServiceSymbol => Function.update tapes 5 graph)
      (roundServiceSetVacant _ 33 rfl)
  rw [fedGraph,List.length_reverse] at first
  have second := feedKeys.runAll (host := roundServiceProgram) rfl keys.reverse middle rfl rfl
  have fedKeys : feedKeys.afterTapes keys.reverse [] middle = roundServiceTapes [(5,keys++graph),(0,graph)] := by
    change Function.update (Function.update middle 5 ([]++keys.reverse.reverse++graph)) 32 [] = _
    simp only [middle,roundServiceTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.reverse_reverse,
      Function.update_idem,Function.update_comm (show (32 : Fin 35) ≠ 5 by decide),
      Function.update_comm (show (32 : Fin 35) ≠ 0 by decide)]
    exact roundServiceSetVacant _ 32 rfl
  rw [fedKeys,List.length_reverse] at second
  have a : RoundServiceRun
      (roundServiceCfg (some (.move .feedGraph)) [(33,graph.reverse),(0,graph),(32,keys.reverse)])
      (roundServiceCfg (some (.move .feedKeys)) [(5,graph),(0,graph),(32,keys.reverse)]) (graph.length+1) := first
  have b : RoundServiceRun (roundServiceCfg (some (.move .feedKeys)) [(5,graph),(0,graph),(32,keys.reverse)])
      (roundServiceCfg (some roundServicePathEntry) [(5,keys++graph),(0,graph)]) (keys.length+1) := second
  simpa only [show graph.length+1+(keys.length+1) = graph.length+keys.length+2 by omega] using roundServiceThen a b

private noncomputable def roundServicePathRun {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (native : TM2OutputsInTime RoundServicePath input (some output) time) (original : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some roundServicePathEntry) [(5,input.map roundServicePathWire),(0,original)])
      (roundServiceCfg (some .inspectPath) [(34,output.map roundServicePathWire),(0,original)]) time := by
  let extra := roundServiceTapes [(0,original)]
  have vacant (slot : Fin 32) : extra (roundServicePathSlots slot) = [] := by
    change Function.update (fun _ : Fin 35 => ([] : List RoundServiceSymbol)) 0 original (roundServicePathSlots slot) = []
    apply Function.update_of_ne
    fin_cases slot <;> decide
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton roundServicePathSlots roundServiceTag .inspectPath extra vacant
    (initList RoundServicePath input) 5 input roundServicePathEntry roundServiceInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton roundServicePathSlots roundServiceTag .inspectPath extra vacant
    (haltList RoundServicePath output) 0 output .inspectPath roundServiceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundServicePathSlots roundServiceTag .inspectPath extra
    (base := RoundServicePath.m) (host := roundServiceProgram) (fun _ => rfl) native
  rw [begin,finish] at run
  exact run

private def roundServiceClearKeys (keys reply : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some .clearKeys) [(32,keys),(0,reply)])
      (roundServiceCfg none [(0,reply)]) (keys.length+1) := by
  induction keys with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    apply roundServiceTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option CanonicalRoundServiceLabel) roundServiceInitial)
    change Function.update (roundServiceTapes [(32,[]),(0,reply)]) 32 [] = roundServiceTapes [(0,reply)]
    simp only [roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_idem]
    apply Function.update_eq_self
  | cons token keys ih =>
    have tick : RoundServiceRun (roundServiceCfg (some .clearKeys) [(32,token::keys),(0,reply)])
        (roundServiceCfg (some .clearKeys) [(32,keys),(0,reply)]) 1 := by
      apply roundServiceTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some CanonicalRoundServiceLabel.clearKeys) roundServiceInitial)
      simp only [roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_idem,Function.update_self,List.tail_cons]
    simpa only [List.length_cons,Nat.add_comm] using roundServiceThen tick ih

private def roundServiceClearPath (served : Bool) (path graph : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some (.clearPath served)) [(34,path),(0,graph)])
      (roundServiceCfg none [(0,steinerForestCanonicalRoundServiceFlag served::roundServiceFinished::graph)]) (path.length+1) := by
  induction path with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    apply roundServiceTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option CanonicalRoundServiceLabel) roundServiceInitial)
    change Function.update (Function.update (Function.update (roundServiceTapes [(34,[]),(0,graph)]) 34 [])
      0 (roundServiceFinished::graph)) 0 (steinerForestCanonicalRoundServiceFlag served::roundServiceFinished::graph) = _
    simp only [roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_idem,
      Function.update_comm (show (34 : Fin 35) ≠ 0 by decide)]
    exact roundServiceSetVacant _ 34 rfl
  | cons token path ih =>
    have tick : RoundServiceRun (roundServiceCfg (some (.clearPath served)) [(34,token::path),(0,graph)])
        (roundServiceCfg (some (.clearPath served)) [(34,path),(0,graph)]) 1 := by
      apply roundServiceTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (.clearPath served) : Option CanonicalRoundServiceLabel) roundServiceInitial)
      simp only [roundServiceTapes,List.foldr_cons,List.foldr_nil,Function.update_idem,Function.update_self,List.tail_cons]
    simpa only [List.length_cons,Nat.add_comm] using roundServiceThen tick ih

private def roundServiceInspectPath (path graph : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some .inspectPath) [(34,path),(0,graph)])
      (roundServiceCfg (some (.clearPath (!path.isEmpty))) [(34,path),(0,graph)]) 1 := by
  cases path <;> exact roundServiceTick rfl

private theorem roundServiceMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def roundServicePathWithClock {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    let rows := steinerPresentArcQueries G
    let raw := encodeSteinerUnaryGraphShortestPath rows source target
    TM2OutputsInTime RoundServicePath raw (some (steinerUnaryGraphShortestPathAnswer rows source target))
      (roundServicePathClock.eval raw.length) := by
  intro rows raw
  unfold roundServicePathClock
  simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphShortestPathMachine_polytime]
    using steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,source,target⟩

/-- Check a completed round, retaining its canonical graph word after the exact reachability marker. -/
noncomputable def steinerUnaryForestCanonicalRoundServiceMachine_run_finished {n : ℕ} (G : Arcs (Fin n))
    (source target : Fin n) :
    let reply := steinerForestCanonicalRoundGraphWord G
    let input := encodeSteinerForestCanonicalRoundService source target reply
    TM2OutputsInTime RoundServiceHost input (some (steinerForestCanonicalRoundServiceAnswer G source target))
      (steinerUnaryForestCanonicalRoundServiceClock.eval input.length) := by
  intro reply input
  let keys := roundServiceKeys source target
  let graph := roundServiceGraph G
  let rows := steinerPresentArcQueries G
  let raw := encodeSteinerUnaryGraphShortestPath rows source target
  let path := steinerUnaryGraphShortestPathAnswer rows source target
  let route := path.map roundServicePathWire
  let flag := decide (source ∈ reaches G target)
  have graphWord : reply = roundServiceFinished::graph := rfl
  have pathInput : raw.map roundServicePathWire = keys++graph := by
    simp only [raw,rows,encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,List.map_append,List.map_map]
    rfl
  have save := roundServiceSaveRun source target reply
  change RoundServiceRun (roundServiceCfg (some (.move .saveKeys)) [(0,input)])
    (roundServiceCfg (some .inspect) [(0,reply),(32,keys.reverse)]) (keys.length+1) at save
  rw [graphWord] at save
  have inspect := roundServiceInspectFinished keys.reverse graph
  have duplicate := roundServiceCopyRun graph keys.reverse
  have prepare := roundServiceFeedRun graph keys
  have native := roundServicePathWithClock G source target
  have search := roundServicePathRun native graph
  change RoundServiceRun (roundServiceCfg (some roundServicePathEntry) [(5,raw.map roundServicePathWire),(0,graph)])
    (roundServiceCfg (some .inspectPath) [(34,route),(0,graph)]) (roundServicePathClock.eval raw.length) at search
  rw [pathInput] at search
  have examine := roundServiceInspectPath route graph
  have flagEq : (!route.isEmpty) = flag := by
    simp only [route,List.isEmpty_map]
    exact roundServicePathFlag G source target
  have erase := roundServiceClearPath flag route graph
  rw [flagEq] at examine
  have run := roundServiceThen (roundServiceThen (roundServiceThen (roundServiceThen (roundServiceThen
    (roundServiceThen save inspect) duplicate) prepare) search) examine) erase
  rw [roundServiceSingleton,roundServiceSingleton] at run
  have inputLength : input.length = keys.length+graph.length+2 := by
    change (keys++roundServiceBoundary::reply).length = _
    rw [graphWord]
    simp only [List.length_append,List.length_cons]
    omega
  have rawLength : raw.length = keys.length+graph.length := by
    have measured := congrArg List.length pathInput
    simpa only [List.length_map,List.length_append] using measured
  have routeFits : route.length ≤ raw.length+steinerFinTM2PushBound RoundServicePath*roundServicePathClock.eval raw.length := by
    simpa only [route,List.length_map] using steinerFinTM2OutputLength_le RoundServicePath native
  have timeFits := roundServiceMonotone roundServicePathClock (show raw.length ≤ input.length by omega)
  change roundServicePathClock.eval raw.length ≤ roundServicePathClock.eval input.length at timeFits
  have spent := Nat.mul_le_mul_left (steinerFinTM2PushBound RoundServicePath) timeFits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change keys.length+1+1+(2*graph.length+2)+(graph.length+keys.length+2)+
    roundServicePathClock.eval raw.length+1+(route.length+1) ≤
      steinerUnaryForestCanonicalRoundServiceClock.eval input.length
  simp only [steinerUnaryForestCanonicalRoundServiceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Nat.add_mul,one_mul]
  omega

/-- A service attempt on an unfinished round preserves the exact shortage reply. -/
noncomputable def steinerUnaryForestCanonicalRoundServiceMachine_run_short {n : ℕ} (source target : Fin n)
    (reply : List RoundServiceSymbol) (short : reply.head? ≠ some roundServiceFinished) :
    let input := encodeSteinerForestCanonicalRoundService source target reply
    TM2OutputsInTime RoundServiceHost input (some reply) (steinerUnaryForestCanonicalRoundServiceClock.eval input.length) := by
  intro input
  let keys := roundServiceKeys source target
  have save := roundServiceSaveRun source target reply
  have look := roundServiceInspectShort keys.reverse reply short
  have swap : roundServiceCfg (some .clearKeys) [(0,reply),(32,keys.reverse)] =
      roundServiceCfg (some .clearKeys) [(32,keys.reverse),(0,reply)] := by
    apply congrArg (TM2.Cfg.mk (some CanonicalRoundServiceLabel.clearKeys) roundServiceInitial)
    exact Function.update_comm (by decide : (32 : Fin 35) ≠ 0) keys.reverse reply (fun _ => [])
  rw [swap] at look
  have erase := roundServiceClearKeys keys.reverse reply
  have run := roundServiceThen (roundServiceThen save look) erase
  rw [roundServiceSingleton,roundServiceSingleton] at run
  have measured : input.length = keys.length+reply.length+1 := by
    change (keys++roundServiceBoundary::reply).length = _
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change keys.length+1+1+(keys.reverse.length+1) ≤ steinerUnaryForestCanonicalRoundServiceClock.eval input.length
  simp only [List.length_reverse,steinerUnaryForestCanonicalRoundServiceClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The proof for a completely decoded prefix measures the current rounding graph's service. -/
noncomputable def steinerUnaryForestCanonicalRoundServiceMachine_run_prefix {n : ℕ}
    (G : Arcs (Fin n)) (h : ℕ) (arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample G h) (source target : Fin n) :
    let rounded := expandHeightForest G (earlyMetricAt G h arrivals samples)
    let input := encodeSteinerForestCanonicalRoundService source target (steinerForestCanonicalRoundGraphWord rounded)
    TM2OutputsInTime RoundServiceHost input
      (some (steinerForestCanonicalRoundServiceAnswer rounded source target))
      (steinerUnaryForestCanonicalRoundServiceClock.eval input.length) :=
  steinerUnaryForestCanonicalRoundServiceMachine_run_finished _ source target

end OnlineReachabilityPreservers
