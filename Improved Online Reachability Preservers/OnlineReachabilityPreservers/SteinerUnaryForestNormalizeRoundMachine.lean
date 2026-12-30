import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoundFromContextMachine

/-! Turn the ordered purchased rows of a completed round into its canonical graph word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev NormalizeRoundSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev NormalizeRoundChild := steinerUnaryCanonicalGraphWordMachine
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype NormalizeRoundSymbol := (steinerUnaryForestOriginalRoundFromContextMachine 0).Γk₀Fin
private instance : Fintype NormalizeRoundChild.Λ := NormalizeRoundChild.ΛFin
private instance : Fintype NormalizeRoundChild.σ := NormalizeRoundChild.σFin

private def normalizeRoundBoundary : NormalizeRoundSymbol := Sum.inl ()
private def normalizeRoundFinished : NormalizeRoundSymbol := Sum.inr (Sum.inr (Sum.inl (some .finished)))
private def normalizeRoundGraphWire (atom : SteinerUnaryCappedRowsSymbol) : NormalizeRoundSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def normalizeRoundGraphEnd : NormalizeRoundSymbol := normalizeRoundGraphWire (Sum.inr none)
private def normalizeRoundArcAtom (atom : Option Bool) : NormalizeRoundSymbol := Sum.inr (Sum.inl (steinerGraphSeedWordSymbol atom))
private def normalizeRoundReadArc : NormalizeRoundSymbol → Option (Option Bool)
  | .inr (.inl (.inr (.inr (.inr atom)))) => some atom
  | _ => none

/-- The original vertex count precedes the exact live rounding reply. -/
def encodeSteinerForestNormalizeRound (vertices : ℕ) (reply : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryArcEnumerationInput vertices).map (normalizeRoundGraphWire ∘ Sum.inr)++
    normalizeRoundBoundary::reply

/-- The completed round keeps its status and has precisely the canonical original graph rows. -/
def steinerForestNormalizeRoundAnswer {n : ℕ} (rows : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  normalizeRoundFinished::(encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)).map normalizeRoundGraphWire

/-- Canonicalizing the whole source schedule gives the exact original expanded round graph. -/
theorem steinerForestNormalizeRoundAnswer_source {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample graph.toFinset h) :
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let rows := jobs.attach.flatMap fun job =>
      steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals samples job.val job.property
    steinerForestNormalizeRoundAnswer rows =
      normalizeRoundFinished::(encodeSteinerUnaryGraphHopCodes
        (steinerPresentArcQueries (expandHeightForest graph.toFinset (earlyMetricAt graph.toFinset h arrivals samples)))).map
        normalizeRoundGraphWire := by
  intro jobs rows
  unfold steinerForestNormalizeRoundAnswer
  rw [show rows.toFinset = expandHeightForest graph.toFinset (earlyMetricAt graph.toFinset h arrivals samples) from
    steinerForestOriginalRoundingRoutes_round h graph.toFinset arrivals samples]

private inductive NormalizeRoundLabel where
  | size | inspect | rows | feed | clear | mark
  | canonical (label : NormalizeRoundChild.Λ)
  deriving Fintype

private abbrev NormalizeRoundRegister := Option NormalizeRoundSymbol × NormalizeRoundChild.σ
private abbrev NormalizeRoundCode := StackMachineTag.Program (Fin 13) NormalizeRoundSymbol NormalizeRoundLabel NormalizeRoundRegister
private def normalizeRoundRegister (seen : Option NormalizeRoundSymbol) : NormalizeRoundRegister :=
  (seen,NormalizeRoundChild.initialState)
private def normalizeRoundInitial := normalizeRoundRegister none
private def normalizeRoundEntry : NormalizeRoundLabel := .canonical NormalizeRoundChild.main
private def normalizeRoundSlots : Fin 12 ↪ Fin 13 := Fin.castLEEmb (by decide)

private def normalizeRoundTag : StackMachineTag SteinerUnaryCappedRowsSymbol NormalizeRoundSymbol NormalizeRoundChild.Λ
    NormalizeRoundLabel NormalizeRoundChild.σ NormalizeRoundRegister where
  writeSymbol := normalizeRoundGraphWire
  readSymbol
    | .inr (.inl (.inr (.inr token))) => some token
    | _ => none
  writeRegister := fun r => (none,r)
  readRegister := Prod.snd
  writeLabel := .canonical
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def normalizeRoundSize : StackPrefixMove (Fin 13) NormalizeRoundSymbol NormalizeRoundLabel NormalizeRoundRegister where
  source := 0
  destination := 12
  apart := by decide
  delimiter := some normalizeRoundBoundary
  insert := []
  again := .size
  after := some .inspect
  initial := normalizeRoundInitial
  record := normalizeRoundRegister
  read := Prod.fst
  read_record _ := rfl

private def normalizeRoundFeed : StackPrefixMove (Fin 13) NormalizeRoundSymbol NormalizeRoundLabel NormalizeRoundRegister where
  source := 12
  destination := 5
  apart := by decide
  delimiter := none
  insert := []
  again := .feed
  after := some normalizeRoundEntry
  initial := normalizeRoundInitial
  record := normalizeRoundRegister
  read := Prod.fst
  read_record _ := rfl

private def normalizeRoundNext (label : NormalizeRoundLabel) : NormalizeRoundCode := load (fun _ => normalizeRoundInitial) (goto fun _ => label)
private def normalizeRoundSeen (r : NormalizeRoundRegister) : Option NormalizeRoundSymbol :=
  (r.1.bind normalizeRoundReadArc).map (normalizeRoundGraphWire ∘ Sum.inr)

private def normalizeRoundProgram : NormalizeRoundLabel → NormalizeRoundCode
  | .size => normalizeRoundSize.code
  | .inspect => peek 0 (fun _ => normalizeRoundRegister) <|
      branch (fun r => decide (r.1 = some normalizeRoundFinished))
        (pop 0 (fun _ => normalizeRoundRegister)
          (push 12 (fun _ => normalizeRoundGraphEnd) (normalizeRoundNext .rows)))
        (normalizeRoundNext .clear)
  | .rows => pop 0 (fun _ => normalizeRoundRegister) <|
      branch (fun r => (normalizeRoundSeen r).isSome)
        (push 12 (fun r => (normalizeRoundSeen r).getD default) (normalizeRoundNext .rows))
        (normalizeRoundNext .feed)
  | .feed => normalizeRoundFeed.code
  | .canonical label => StackIndexEmbedding.statement normalizeRoundSlots
      (normalizeRoundTag.returningStatement .mark (NormalizeRoundChild.m label))
  | .mark => push 0 (fun _ => normalizeRoundFinished) (load (fun _ => normalizeRoundInitial) halt)
  | .clear => pop 12 (fun _ => normalizeRoundRegister) <|
      branch (fun r => r.1.isSome) (normalizeRoundNext .clear) (load (fun _ => normalizeRoundInitial) halt)

/-- Normalize the completed arc rows and preserve a short round's exact status and continuation. -/
abbrev steinerUnaryForestNormalizeRoundMachine : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 0
  Γ _ := NormalizeRoundSymbol
  Λ := NormalizeRoundLabel
  σ := NormalizeRoundRegister
  m := normalizeRoundProgram
  main := .size
  initialState := normalizeRoundInitial

/-- Apart from canonicalizing the completed graph, the normalization uses linear scans. -/
noncomputable def steinerUnaryForestNormalizeRoundClock : Polynomial ℕ :=
  steinerUnaryCanonicalGraphWordClock+Polynomial.C 2*Polynomial.X+Polynomial.C 4


private abbrev NormalizeRoundHost := steinerUnaryForestNormalizeRoundMachine
private def normalizeRoundTapes (active graph held : List NormalizeRoundSymbol) : Fin 13 → List NormalizeRoundSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 12 held) 5 graph) 0 active
private def normalizeRoundCfg (label : Option NormalizeRoundLabel) (active graph held : List NormalizeRoundSymbol) : NormalizeRoundHost.Cfg :=
  ⟨label,normalizeRoundInitial,normalizeRoundTapes active graph held⟩
private abbrev NormalizeRoundRun (a b : NormalizeRoundHost.Cfg) (time : ℕ) :=
  EvalsToInTime NormalizeRoundHost.step a (some b) time
private def normalizeRoundThen {a b c : NormalizeRoundHost.Cfg} {x y : ℕ} (first : NormalizeRoundRun a b x)
    (second : NormalizeRoundRun b c y) : NormalizeRoundRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def normalizeRoundTick {a b : NormalizeRoundHost.Cfg} (step : NormalizeRoundHost.step a = some b) : NormalizeRoundRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private theorem normalizeRoundLive (active graph held : List NormalizeRoundSymbol) :
    normalizeRoundTapes active graph held 0 = active := Function.update_self ..
private theorem normalizeRoundHeld (active graph held : List NormalizeRoundSymbol) :
    normalizeRoundTapes active graph held 12 = held := by
  simp only [normalizeRoundTapes,Function.update_of_ne (by decide : (12 : Fin 13) ≠ 0),
    Function.update_of_ne (by decide : (12 : Fin 13) ≠ 5),Function.update_self]

private theorem normalizeRoundSetLive (active graph held word : List NormalizeRoundSymbol) :
    Function.update (normalizeRoundTapes active graph held) 0 word = normalizeRoundTapes word graph held := by
  simp only [normalizeRoundTapes,Function.update_idem]
private theorem normalizeRoundSetGraph (active graph held word : List NormalizeRoundSymbol) :
    Function.update (normalizeRoundTapes active graph held) 5 word = normalizeRoundTapes active word held := by
  unfold normalizeRoundTapes
  rw [Function.update_comm (by decide : (0 : Fin 13) ≠ 5),Function.update_idem]
private theorem normalizeRoundSetHeld (active graph held word : List NormalizeRoundSymbol) :
    Function.update (normalizeRoundTapes active graph held) 12 word = normalizeRoundTapes active graph word := by
  unfold normalizeRoundTapes
  rw [Function.update_comm (by decide : (0 : Fin 13) ≠ 12),Function.update_comm (by decide : (5 : Fin 13) ≠ 12),
    Function.update_idem]

private theorem normalizeRoundSingleton (label : Option NormalizeRoundLabel) (word : List NormalizeRoundSymbol) :
    normalizeRoundCfg label word [] [] = ⟨label,normalizeRoundInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label normalizeRoundInitial)
  rw [normalizeRoundTapes,Function.update_eq_self,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 13 => []) 0 word slot

private def normalizeRoundCountWord (n : ℕ) : List NormalizeRoundSymbol :=
  (encodeSteinerUnaryArcEnumerationInput n).map (normalizeRoundGraphWire ∘ Sum.inr)

private def normalizeRoundSizeRun (n : ℕ) (reply : List NormalizeRoundSymbol) :
    let header := normalizeRoundCountWord n
    NormalizeRoundRun (normalizeRoundCfg (some .size) (encodeSteinerForestNormalizeRound n reply) [] [])
      (normalizeRoundCfg (some .inspect) reply [] header.reverse) (header.length+1) := by
  let header := normalizeRoundCountWord n
  let suffix := normalizeRoundBoundary::reply
  let tapes := normalizeRoundTapes (header++suffix) [] []
  have allowed (token : NormalizeRoundSymbol) (mem : token ∈ header) : normalizeRoundSize.accept (some token) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have run := normalizeRoundSize.run (host := normalizeRoundProgram) rfl header suffix tapes rfl allowed rfl
  have after : normalizeRoundSize.afterTapes header suffix tapes = normalizeRoundTapes reply [] header.reverse := by
    change Function.update (Function.update tapes 12 ([]++header.reverse++[])) 0 reply = _
    simp only [tapes,List.nil_append,List.append_nil,normalizeRoundSetHeld,normalizeRoundSetLive]
  rw [after] at run
  exact run

private def normalizeRoundBeginRows (rows header : List NormalizeRoundSymbol) :
    NormalizeRoundRun (normalizeRoundCfg (some .inspect) (normalizeRoundFinished::rows) [] header)
      (normalizeRoundCfg (some .rows) rows [] (normalizeRoundGraphEnd::header)) 1 := by
  apply normalizeRoundTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some NormalizeRoundLabel.rows) normalizeRoundInitial)
  rw [normalizeRoundSetLive,normalizeRoundHeld,normalizeRoundSetHeld]
  rfl

private def normalizeRoundRowsRun (atoms : List (Option Bool)) (held : List NormalizeRoundSymbol) :
    let tagged := atoms.map (normalizeRoundGraphWire ∘ Sum.inr)
    NormalizeRoundRun (normalizeRoundCfg (some .rows) (atoms.map normalizeRoundArcAtom++[normalizeRoundBoundary]) [] held)
      (normalizeRoundCfg (some .feed) [] [] (tagged.reverse++held)) (atoms.length+1) := by
  induction atoms generalizing held with
  | nil =>
    simp only [List.map_nil,List.nil_append,List.reverse_nil,List.length_nil,Nat.zero_add]
    apply normalizeRoundTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some NormalizeRoundLabel.feed) normalizeRoundInitial)
    exact normalizeRoundSetLive [normalizeRoundBoundary] [] held []
  | cons atom atoms ih =>
    let word := atoms.map normalizeRoundArcAtom++[normalizeRoundBoundary]
    let tagged := normalizeRoundGraphWire (Sum.inr atom)
    have tick : NormalizeRoundRun (normalizeRoundCfg (some .rows) (normalizeRoundArcAtom atom::word) [] held)
        (normalizeRoundCfg (some .rows) word [] (tagged::held)) 1 := by
      apply normalizeRoundTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some NormalizeRoundLabel.rows) normalizeRoundInitial)
      rw [normalizeRoundSetLive,normalizeRoundHeld,normalizeRoundSetHeld]
      rfl
    have run := normalizeRoundThen tick (ih (tagged::held))
    simpa only [word,tagged,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      Function.comp_apply,List.nil_append,List.length_cons,Nat.add_comm] using run

private def normalizeRoundFeedRun (word : List NormalizeRoundSymbol) :
    NormalizeRoundRun (normalizeRoundCfg (some .feed) [] [] word.reverse)
      (normalizeRoundCfg (some normalizeRoundEntry) [] word []) (word.length+1) := by
  let tapes := normalizeRoundTapes [] [] word.reverse
  have run := normalizeRoundFeed.runAll (host := normalizeRoundProgram) rfl word.reverse tapes rfl rfl
  have after : normalizeRoundFeed.afterTapes word.reverse [] tapes = normalizeRoundTapes [] word [] := by
    change Function.update (Function.update tapes 5 ([]++word.reverse.reverse++[])) 12 [] = _
    simp only [tapes,List.nil_append,List.append_nil,List.reverse_reverse,normalizeRoundSetGraph,normalizeRoundSetHeld]
  rw [after,List.length_reverse] at run
  exact run

private theorem normalizeRoundGraphSource {n : ℕ} (rows : List (Fin n × Fin n)) :
    let bytes := encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)
    (encodeSteinerUnaryGraphHopCodes rows).map normalizeRoundGraphWire =
      normalizeRoundCountWord n++normalizeRoundGraphEnd::bytes.map (normalizeRoundGraphWire ∘ Sum.inr) := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,normalizeRoundCountWord,normalizeRoundGraphEnd,
    List.map_append,List.map_cons,List.map_map,Function.comp_def]

private noncomputable def normalizeRoundCanonical {n : ℕ} (rows : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes rows
    let out := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)
    NormalizeRoundRun (normalizeRoundCfg (some normalizeRoundEntry) [] (raw.map normalizeRoundGraphWire) [])
      (normalizeRoundCfg none (normalizeRoundFinished::out.map normalizeRoundGraphWire) [] [])
      (steinerUnaryCanonicalGraphWordClock.eval raw.length+1) := by
  let raw := encodeSteinerUnaryGraphHopCodes rows
  let out := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)
  let extra : Fin 13 → List NormalizeRoundSymbol := fun _ => []
  have empty (slot : Fin 12) : extra (normalizeRoundSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton normalizeRoundSlots normalizeRoundTag .mark extra empty
    (initList NormalizeRoundChild raw) 5 raw normalizeRoundEntry normalizeRoundInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton normalizeRoundSlots normalizeRoundTag .mark extra empty
    (haltList NormalizeRoundChild out) 0 out .mark normalizeRoundInitial rfl rfl (fun _ => rfl)
  have native := steinerUnaryCanonicalGraphWordMachine_run rows
  have run := StackIndexEmbedding.mountedReturn_run normalizeRoundSlots normalizeRoundTag .mark extra
    (base := NormalizeRoundChild.m) (host := normalizeRoundProgram) (fun _ => rfl) native
  have input : Function.update extra (normalizeRoundSlots 5) (raw.map normalizeRoundTag.writeSymbol) =
      normalizeRoundTapes [] (raw.map normalizeRoundGraphWire) [] := by
    funext slot
    by_cases live : slot = 0
    · subst slot
      rfl
    · simp [extra,normalizeRoundTapes,Function.update_apply,show normalizeRoundSlots 5 = 5 from rfl,normalizeRoundTag,live]
  have output : Function.update extra (normalizeRoundSlots 0) (out.map normalizeRoundTag.writeSymbol) =
      normalizeRoundTapes (out.map normalizeRoundGraphWire) [] [] := by
    funext slot
    simp [extra,normalizeRoundTapes,Function.update_apply,show normalizeRoundSlots 0 = 0 from rfl,normalizeRoundTag]
  rw [begin,finish,input,output] at run
  have tag : NormalizeRoundRun (normalizeRoundCfg (some .mark) (out.map normalizeRoundGraphWire) [] [])
      (normalizeRoundCfg none (normalizeRoundFinished::out.map normalizeRoundGraphWire) [] []) 1 := by
    apply normalizeRoundTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option NormalizeRoundLabel) normalizeRoundInitial)
    rw [normalizeRoundLive,normalizeRoundSetLive]
  exact normalizeRoundThen run tag

private def normalizeRoundClear (reply held : List NormalizeRoundSymbol) :
    NormalizeRoundRun (normalizeRoundCfg (some .clear) reply [] held) (normalizeRoundCfg none reply [] []) (held.length+1) := by
  induction held with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    apply normalizeRoundTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option NormalizeRoundLabel) normalizeRoundInitial)
    exact normalizeRoundSetHeld reply [] [] []
  | cons word held ih =>
    have one : NormalizeRoundRun (normalizeRoundCfg (some .clear) reply [] (word::held))
        (normalizeRoundCfg (some .clear) reply [] held) 1 := by
      apply normalizeRoundTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some NormalizeRoundLabel.clear) normalizeRoundInitial)
      exact normalizeRoundSetHeld reply [] (word::held) held
    simpa only [List.length_cons,Nat.add_comm] using normalizeRoundThen one ih

private theorem normalizeRoundMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Normalize exactly the completed reply, keeping the original vertex header even for isolated vertices. -/
noncomputable def steinerUnaryForestNormalizeRoundMachine_run_finished {n : ℕ} (rows : List (Fin n × Fin n)) :
    let reply := steinerForestScheduledJobRouteRowsAnswer (rows.map steinerUnaryArcValues) [] .finished []
    let input := encodeSteinerForestNormalizeRound n reply
    TM2OutputsInTime NormalizeRoundHost input (some (steinerForestNormalizeRoundAnswer rows))
      (steinerUnaryForestNormalizeRoundClock.eval input.length) := by
  intro reply input
  let bytes := encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)
  let raw := encodeSteinerUnaryGraphHopCodes rows
  let graph := raw.map normalizeRoundGraphWire
  let header := normalizeRoundCountWord n
  let body := bytes.map normalizeRoundArcAtom++[normalizeRoundBoundary]
  have packed : reply = normalizeRoundFinished::body := by
    simp only [reply,steinerForestScheduledJobRouteRowsAnswer,List.append_nil,List.map_nil,body,bytes]
    rfl
  have first := normalizeRoundSizeRun n reply
  dsimp only at first
  have inspect := normalizeRoundBeginRows body header.reverse
  have scan := normalizeRoundRowsRun bytes (normalizeRoundGraphEnd::header.reverse)
  have captured : (bytes.map (normalizeRoundGraphWire ∘ Sum.inr)).reverse++normalizeRoundGraphEnd::header.reverse = graph.reverse := by
    change _ = ((encodeSteinerUnaryGraphHopCodes rows).map normalizeRoundGraphWire).reverse
    rw [normalizeRoundGraphSource rows,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  dsimp only at scan
  rw [captured] at scan
  have feed := normalizeRoundFeedRun graph
  have last := normalizeRoundCanonical rows
  rw [packed] at first
  have run := normalizeRoundThen (normalizeRoundThen (normalizeRoundThen (normalizeRoundThen first inspect) scan) feed) last
  rw [normalizeRoundSingleton,normalizeRoundSingleton] at run
  have measured : input.length = header.length+bytes.length+3 := by
    change (header++normalizeRoundBoundary::reply).length = _
    rw [packed]
    simp only [body,List.length_append,List.length_cons,List.length_map,List.length_nil]
    omega
  have innerLen : raw.length = header.length+bytes.length+1 := by
    have len := congrArg List.length (normalizeRoundGraphSource rows)
    simp only [List.length_map,List.length_append,List.length_cons] at len
    omega
  have fits : raw.length ≤ input.length := by omega
  have clock := normalizeRoundMono steinerUnaryCanonicalGraphWordClock fits
  change steinerUnaryCanonicalGraphWordClock.eval raw.length ≤ steinerUnaryCanonicalGraphWordClock.eval input.length at clock
  have native : NormalizeRoundRun
      ⟨some .size,normalizeRoundInitial,fun slot => if slot = 0 then input else []⟩
      ⟨none,normalizeRoundInitial,fun slot => if slot = 0 then steinerForestNormalizeRoundAnswer rows else []⟩
      (header.length+1+1+(bytes.length+1)+(graph.length+1)+(steinerUnaryCanonicalGraphWordClock.eval raw.length+1)) := by
    rw [show input = encodeSteinerForestNormalizeRound n (normalizeRoundFinished::body) by
      dsimp only [input]; rw [packed]]
    exact run
  refine ⟨native.toEvalsTo,native.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestNormalizeRoundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    graph,List.length_map]
  omega

/-- Preserve the exact reply byte for byte whenever the round does not report completion. -/
noncomputable def steinerUnaryForestNormalizeRoundMachine_run_short (n : ℕ) (reply : List NormalizeRoundSymbol)
    (unfinished : reply.head? ≠ some normalizeRoundFinished) :
    let input := encodeSteinerForestNormalizeRound n reply
    TM2OutputsInTime NormalizeRoundHost input (some reply) (steinerUnaryForestNormalizeRoundClock.eval input.length) := by
  let header := normalizeRoundCountWord n
  let input := encodeSteinerForestNormalizeRound n reply
  have start := normalizeRoundSizeRun n reply
  have decide : decide (reply.head? = some normalizeRoundFinished) = false := decide_eq_false unfinished
  have turn : NormalizeRoundRun (normalizeRoundCfg (some .inspect) reply [] header.reverse)
      (normalizeRoundCfg (some .clear) reply [] header.reverse) 1 := by
    apply normalizeRoundTick
    change some (TM2.stepAux (normalizeRoundProgram .inspect) normalizeRoundInitial
      (normalizeRoundTapes reply [] header.reverse)) = _
    simp only [normalizeRoundProgram,TM2.stepAux,normalizeRoundLive,normalizeRoundRegister,decide,Bool.cond_false]
    rfl
  have finish := normalizeRoundClear reply header.reverse
  have run := normalizeRoundThen (normalizeRoundThen start turn) finish
  rw [normalizeRoundSingleton,normalizeRoundSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change header.length+1+1+(header.reverse.length+1) ≤ steinerUnaryForestNormalizeRoundClock.eval input.length
  have measured : input.length = header.length+reply.length+1 := by
    change (header++normalizeRoundBoundary::reply).length = _
    simp only [List.length_append,List.length_cons]
    omega
  simp only [List.length_reverse,steinerUnaryForestNormalizeRoundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega


/-- A completed round's canonical word has a polynomial length bound in the original input. -/
noncomputable def steinerUnaryForestNormalizeRoundSize : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound NormalizeRoundHost)*steinerUnaryForestNormalizeRoundClock

theorem steinerForestNormalizeRoundAnswer_length_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    let reply := steinerForestScheduledJobRouteRowsAnswer (rows.map steinerUnaryArcValues) [] .finished []
    let input := encodeSteinerForestNormalizeRound n reply
    (steinerForestNormalizeRoundAnswer rows).length ≤ steinerUnaryForestNormalizeRoundSize.eval input.length := by
  simpa only [steinerUnaryForestNormalizeRoundSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    using steinerFinTM2OutputLength_le NormalizeRoundHost (steinerUnaryForestNormalizeRoundMachine_run_finished rows)

end OnlineReachabilityPreservers
