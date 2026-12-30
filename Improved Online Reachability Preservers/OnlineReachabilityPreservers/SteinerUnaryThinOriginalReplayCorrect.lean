import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayMachine

/-! The native original input and chronological reveal stream realize the canonical thin fold. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinOriginalCorrectWord := List SteinerThinTraceSymbol
private abbrev ThinOriginalCorrectSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool
private def thinOriginalCorrectRecords {n height : ℕ} (G : Arcs (Fin n)) (seed : ThinOriginalCorrectSeed G height) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
private abbrev ThinOriginalCorrectQueue := steinerUnaryThinQueueStepMachine

private def thinOriginalCorrectSharedSlots : Fin 10 → Fin 158 := ![147,148,13,14,63,64,65,66,9,156]

private theorem thinOriginalCorrectSharedSlots_eq (port : Fin 10) :
    steinerUnaryThinOriginalReplaySlots (Fin.castAdd 1 (Fin.natAdd 78 port))=thinOriginalCorrectSharedSlots port := by
  fin_cases port <;> rfl

private def thinOriginalCorrectSharedWords (fields : SteinerThinTraceField → List SteinerGraphSeedStartSymbol) :
    Fin 10 → ThinOriginalCorrectWord :=
  ![[],[],(fields .dimension).reverse.map Sum.inr,(fields .supply).reverse.map Sum.inr,
    (fields .arcs).reverse.map Sum.inr,(fields .tableKeys).reverse.map Sum.inr,
    (fields .ceiling).reverse.map Sum.inr,(fields .factor).reverse.map Sum.inr,(fields .samples).reverse.map Sum.inr,[]]

private theorem thinOriginalCorrectSharedWords_eq (tapes : Fin 158 → ThinOriginalCorrectWord)
    (shared : SteinerThinTraceField → List SteinerGraphSeedStartSymbol)
    (source : tapes 147=[]) (target : tapes 148=[]) (scratch : tapes 156=[])
    (dimension : tapes 13=(shared .dimension).reverse.map Sum.inr)
    (supply : tapes 14=(shared .supply).reverse.map Sum.inr)
    (arcs : tapes 63=(shared .arcs).reverse.map Sum.inr)
    (keys : tapes 64=(shared .tableKeys).reverse.map Sum.inr)
    (ceiling : tapes 65=(shared .ceiling).reverse.map Sum.inr)
    (factor : tapes 66=(shared .factor).reverse.map Sum.inr)
    (samples : tapes 9=(shared .samples).reverse.map Sum.inr) (port : Fin 10) :
    thinOriginalCorrectSharedWords shared port=tapes (thinOriginalCorrectSharedSlots port) := by
  fin_cases port
  · exact source.symm
  · exact target.symm
  · exact dimension.symm
  · exact supply.symm
  · exact arcs.symm
  · exact keys.symm
  · exact ceiling.symm
  · exact factor.symm
  · exact samples.symm
  · exact scratch.symm

private def thinOriginalCorrectReadyTapes (fields : SteinerThinTraceField → List SteinerGraphSeedStartSymbol)
    (queue table saved : ThinOriginalCorrectWord) (port : Fin 89) : ThinOriginalCorrectWord :=
  Fin.addCases (m := 88) (n := 1) (motive := fun _ => ThinOriginalCorrectWord)
    (fun i : Fin 88 => Fin.addCases (m := 78) (n := 10) (motive := fun _ => ThinOriginalCorrectWord)
      (fun work : Fin 78 => if work=76 then table else if work=77 then saved else [])
      (thinOriginalCorrectSharedWords fields) i)
    (fun _ : Fin 1 => queue) port

private theorem thinOriginalCorrectReadyTapes_eq (tapes : Fin 158 → ThinOriginalCorrectWord)
    (fields : SteinerThinTraceField → List SteinerGraphSeedStartSymbol) (queue table saved : ThinOriginalCorrectWord)
    (high : ∀ port : Fin 89, tapes (Fin.natAdd 69 port)=(if port=88 then queue else if port=77 then saved else []))
    (loads : tapes 67=table)
    (shared : ∀ port, thinOriginalCorrectSharedWords fields port=tapes (thinOriginalCorrectSharedSlots port))
    (port : Fin 89) :
    thinOriginalCorrectReadyTapes fields queue table saved port=tapes (steinerUnaryThinOriginalReplaySlots port) := by
  refine Fin.addCases (m := 88) (n := 1) ?_ ?_ port
  · intro lower
    refine Fin.addCases (m := 78) (n := 10) ?_ ?_ lower
    · intro work
      let i : Fin 89 := Fin.castAdd 1 (Fin.castAdd 10 work)
      change thinOriginalCorrectReadyTapes fields queue table saved i=tapes (steinerUnaryThinOriginalReplaySlots i)
      simp only [i,thinOriginalCorrectReadyTapes,Fin.addCases_left]
      by_cases atTable : work=76
      · subst work
        exact loads.symm
      by_cases atRecords : work=77
      · subst work
        exact (high 77).symm
      have value76 : work.val≠76 := fun same => atTable (Fin.ext same)
      have value77 : work.val≠77 := fun same => atRecords (Fin.ext same)
      have ordinary : i.val<76 := by
        change work.val<76
        omega
      have awayQueue : i≠88 := by
        intro same
        have value := congrArg (Fin.val : Fin 89→ℕ) same
        change i.val=88 at value
        omega
      have awayRecords : i≠77 := by
        intro same
        have value := congrArg (Fin.val : Fin 89→ℕ) same
        change i.val=77 at value
        omega
      change (if work=76 then table else if work=77 then saved else [])=tapes (steinerUnaryThinOriginalReplaySlots i)
      rw [ite_eq_right atTable,ite_eq_right atRecords,steinerUnaryThinOriginalReplaySlots_low i ordinary,high,
        ite_eq_right awayQueue,ite_eq_right awayRecords]
    · intro j
      simp only [thinOriginalCorrectReadyTapes,Fin.addCases_left,Fin.addCases_right,thinOriginalCorrectSharedSlots_eq]
      exact shared j
  · intro last
    have index : last=0 := Subsingleton.elim _ _
    subst last
    exact (high 88).symm

private theorem thinOriginalCorrectQueue_agrees (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (external : List Bool) (seed : ThinOriginalCorrectSeed graph.toFinset height)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalCorrectWord) :
    let G := graph.toFinset
    let shared := steinerUnaryThinOriginalSharedFields G (thinOriginalCorrectRecords G seed)
    let queue := encodeSteinerUnaryThinQueue requests
    let cells := steinerUnaryCanonicalThinCells n G.card
    let table := (steinerUnaryThinLiveTable cells).reverse
    let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
    let ready := steinerUnaryThinQueueStepReady shared queue table saved
    ∀ port, ready.stk port=steinerUnaryThinOriginalReplayTapes startup.stk queue saved
      (steinerUnaryThinOriginalReplaySlots port) := by
  intro G shared queue cells table startup ready port
  let lifted := steinerUnaryThinOriginalReplayTapes startup.stk queue saved
  have lowBank (p : Fin 69) : lifted (Fin.castAdd 89 p)=(startup.stk p).map Sum.inr := by
    change Fin.addCases (m := 69) (n := 89) (motive := fun _ => ThinOriginalCorrectWord)
      (fun i => (startup.stk i).map Sum.inr) _ (Fin.castAdd 89 p)=_
    rw [Fin.addCases_left]
  have highBank (p : Fin 89) : lifted (Fin.natAdd 69 p)=(if p=88 then queue else if p=77 then saved else []) := by
    unfold lifted steinerUnaryThinOriginalReplayTapes
    rw [Fin.addCases_right]
    rfl
  obtain ⟨status,graphWord,dimension,supply,arcs,keys,ceiling,factor,samples,cellsWord⟩ :=
    steinerUnaryThinOriginalStartupPrepared_tapes height graph external seed
  let tagWord : List SteinerGraphSeedStartSymbol → ThinOriginalCorrectWord := List.map Sum.inr
  have loads : lifted 67=table := by
    refine (lowBank 67).trans ?_
    change tagWord (startup.stk 67)=table
    rw [cellsWord]
    simp only [tagWord,table,steinerUnaryThinLiveTable,List.map_reverse]
    rfl
  have stable (p : Fin 10) := thinOriginalCorrectSharedWords_eq lifted shared (highBank 78) (highBank 79) (highBank 87)
    ((lowBank 13).trans (congrArg tagWord dimension)) ((lowBank 14).trans (congrArg tagWord supply))
    ((lowBank 63).trans (congrArg tagWord arcs)) ((lowBank 64).trans (congrArg tagWord keys))
    ((lowBank 65).trans (congrArg tagWord ceiling)) ((lowBank 66).trans (congrArg tagWord factor))
    ((lowBank 9).trans (congrArg tagWord samples)) p
  have chart : ready.stk=thinOriginalCorrectReadyTapes shared queue table saved :=
    steinerUnaryThinQueueStepReady_tapes shared queue table saved
  exact (congrFun chart port).trans (thinOriginalCorrectReadyTapes_eq lifted shared queue table saved highBank loads stable port)

/-- The accepted original input runs the exact chronological fractional fold and service records. -/
noncomputable def steinerUnaryThinOriginalReplayMachine_ready (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinOriginalCorrectSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalCorrectWord) :
    let G := graph.toFinset
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let ceiling := G.card.bits
    let factor := (thinRoundingFactor n (steinerThinThreshold n)).bits
    let records := thinOriginalCorrectRecords G seed
    let samples := steinerUnaryThinCacheCanonicalSamples G records
    let shared := steinerUnaryThinOriginalSharedFields G records
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let queue := encodeSteinerUnaryThinQueue requests
    let cells := steinerUnaryCanonicalThinCells n G.card
    let initial := steinerUnaryThinOriginalStartupPrepared height graph external seed
    let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples G.card requests cells
    let final := steinerUnaryThinQueueStepHalted shared (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++saved)
    let work := steinerUnaryThinQueueTraceClock.eval (n+(encodeSteinerUnaryCanonicalThinTrace G records requests).length)
    let tm := steinerUnaryThinOriginalReplayMachine height
    EvalsToInTime tm.step (steinerUnaryThinOriginalReplayStart height input queue saved)
      (some (steinerUnaryThinOriginalReplayHalted height initial queue saved final))
      ((steinerUnaryThinOriginalStartupClock height).eval input.length+work+2) := by
  intro G arcs keys ceiling factor records samples shared input queue cells initial result final work tm
  let first := steinerUnaryThinQueueStepReady shared queue (steinerUnaryThinLiveTable cells).reverse saved
  have same (demand : Fin n × Fin n) (_ : demand∈requests) :
      steinerThinTraceFieldsWithoutEndpoints (steinerThinTraceFieldWords arcs keys ceiling factor samples demand G.card)=
        steinerThinTraceFieldsWithoutEndpoints shared := by
    funext part
    cases part <;> rfl
  have drive := steinerUnaryThinQueueStepMachine_trace arcs keys cells ceiling factor samples requests G.card shared saved same
  have startup := steinerUnaryThinOriginalStartupMachine_ready height graph bits external seed decoded
  have accepted := (steinerUnaryThinOriginalStartupPrepared_tapes height graph external seed).1
  exact steinerUnaryThinOriginalReplayMachine_accept height input initial queue saved rfl accepted first final rfl rfl rfl work
    (thinOriginalCorrectQueue_agrees height graph external seed requests saved) startup drive

end OnlineReachabilityPreservers
