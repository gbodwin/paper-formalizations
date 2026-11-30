import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestScheduledLegEndpoints

/-! Recover the directed endpoint keys from the actual selected leg reply. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerForestScheduledLegEndpointSymbol := Unit ⊕ (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledJobChoiceSymbol)
private abbrev LegEndpointSymbol := SteinerForestScheduledLegEndpointSymbol
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SteinerForestScheduledJobChoiceSymbol := (steinerUnaryForestScheduledJobChoiceMachine 0).Γk₀Fin

private def legEndpointJob (token : SteinerForestScheduledJobChoiceSymbol) : LegEndpointSymbol := Sum.inr (Sum.inr token)
private def legEndpointRoute (token : SteinerGraphSeedStartSymbol) : LegEndpointSymbol := Sum.inr (Sum.inl token)
private def legEndpointRow (token : SteinerForestRoundingJobLegSymbol) : SteinerForestScheduledJobChoiceSymbol := Sum.inr (Sum.inr (Sum.inr token))
private def legEndpointCoordinate (token : SteinerSeedLowCellLookupSymbol) : LegEndpointSymbol := legEndpointJob (legEndpointRow (Sum.inr (Sum.inr token)))
private def legEndpointFound : LegEndpointSymbol := legEndpointJob (legEndpointRow (Sum.inl true))
private def legEndpointStop : LegEndpointSymbol := legEndpointJob (legEndpointRow (Sum.inl false))
private def legEndpointSelected : LegEndpointSymbol := legEndpointJob (Sum.inl (some (.decided true)))
private def legEndpointInputTally : LegEndpointSymbol := legEndpointCoordinate (Sum.inr (steinerGraphSeedWordSymbol (some true)))
private def legEndpointFieldEnd : LegEndpointSymbol := legEndpointCoordinate (Sum.inl ())
private def legEndpointRankEnd : LegEndpointSymbol := legEndpointCoordinate (steinerForestSeedPositionRankWire (Sum.inl ()))
private def legEndpointSide (outward : Bool) : LegEndpointSymbol := legEndpointCoordinate (Sum.inr (steinerGraphSeedWordSymbol (some outward)))
private def legEndpointBoundary : LegEndpointSymbol := Sum.inl ()
private def legEndpointKeyTally : LegEndpointSymbol := legEndpointRoute (Sum.inr (Sum.inr (Sum.inr (some true))))
private def legEndpointKeyEnd : LegEndpointSymbol := legEndpointRoute (Sum.inr (Sum.inr (Sum.inr none)))
private abbrev legEndpointTallies (count : ℕ) := List.replicate count legEndpointKeyTally

/-- Read the selected marker, the original coordinates, and the original remaining job words. -/
def encodeSteinerForestScheduledLegEndpointInput (coords : SteinerForestSeedLegCoordinates) (later : List SteinerForestScheduledJobChoiceSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  legEndpointSelected::legEndpointFound::((encodeSteinerForestSeedLegCoordinates coords).map legEndpointCoordinate++legEndpointStop::later.map legEndpointJob)

/-- Output route keys in target-then-source order before the unchanged schedule. -/
def steinerForestScheduledLegEndpointAnswer (coords : SteinerForestSeedLegCoordinates) (later : List SteinerForestScheduledJobChoiceSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  let ends := steinerForestScheduledLegEndpoints coords
  legEndpointTallies ends.2++legEndpointKeyEnd::(legEndpointTallies ends.1++legEndpointKeyEnd::legEndpointBoundary::later.map legEndpointJob)

/-- At a selected original job this is the exact native choice output under its input tag. -/
theorem encodeSteinerForestScheduledLegEndpointInput_original (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob)
    (nonempty : (steinerForestScheduledTierCoordinates h G job member).labels ≠ []) :
    let coords := steinerForestScheduledTierCoordinates h G job member
    let later := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map legEndpointRow
    encodeSteinerForestScheduledLegEndpointInput coords later =
      (steinerForestScheduledJobChoiceAnswer h (.decided true) coords ⟨n,job::rest⟩).map legEndpointJob := by
  intro coords later
  have live : (!coords.labels.isEmpty) = true := by
    cases equal : coords.labels with
    | nil => exact (nonempty equal).elim
    | cons first rest => rfl
  rw [steinerForestScheduledJobChoiceAnswer,live,steinerForestRoundingJobLegAnswer_original h G job member rest]
  simp only [encodeSteinerForestScheduledLegEndpointInput,later,List.map_cons,List.map_append,List.map_map]
  rfl

/-- The endpoint words are exactly the two control fields used by the native shortest-path worker. -/
theorem steinerForestScheduledLegEndpointKeys_shortestPath {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    (encodeSteinerUnaryGraphShortestPath rows source target).map legEndpointRoute =
      legEndpointTallies target.val++legEndpointKeyEnd::(legEndpointTallies source.val++legEndpointKeyEnd::
        (encodeSteinerUnaryGraphHopCodes rows).map (fun token => legEndpointRoute (Sum.inr (Sum.inr token)))) := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,
    List.flatMap_nil,List.map_append,List.map_replicate,List.map_map,List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private inductive LegEndpointField where
  | trial | root | tier
  deriving DecidableEq

private instance : Fintype LegEndpointField where
  elems := {.trial,.root,.tier}
  complete field := by cases field <;> decide

private inductive LegEndpointLabel where
  | start | scan (field : LegEndpointField) | side
  | reverse (outward : Bool) | childRecord (outward : Bool)
  | readLabel (parent outward : Bool) | clearHistory (outward : Bool) | clearRoot (outward : Bool)
  | beginKeys (outward rootParent : Bool) | sourceKey (outward rootParent : Bool)
  | keyDivider (outward rootParent : Bool) | targetKey (outward rootParent : Bool)
  deriving Fintype

private abbrev LegEndpointRegister := Option LegEndpointSymbol
private abbrev LegEndpointCode := StackMachineTag.Program (Fin 5) LegEndpointSymbol LegEndpointLabel LegEndpointRegister

private def legEndpointNext (label : LegEndpointLabel) : LegEndpointCode := load (fun _ => none) (goto fun _ => label)
private def legEndpointPop (slot : Fin 5) (rest : LegEndpointCode) : LegEndpointCode := pop slot (fun _ seen => seen) rest
private def legEndpointPut (slot : Fin 5) (symbol : LegEndpointSymbol) (rest : LegEndpointCode) : LegEndpointCode := push slot (fun _ => symbol) rest
private def legEndpointAfterField : LegEndpointField → LegEndpointLabel
  | .trial => .scan .root
  | .root => .scan .tier
  | .tier => .side

private def legEndpointParentPort (rootParent : Bool) : Fin 5 := if rootParent then 2 else 4
private def legEndpointSourcePort (outward rootParent : Bool) : Fin 5 := if outward then legEndpointParentPort rootParent else 3
private def legEndpointTargetPort (outward rootParent : Bool) : Fin 5 := if outward then 3 else legEndpointParentPort rootParent

private def legEndpointTransfer (source destination : Fin 5) (different : source ≠ destination)
    (delimiter : Option LegEndpointSymbol) (again : LegEndpointLabel) (after : Option LegEndpointLabel) :
    StackPrefixMove (Fin 5) LegEndpointSymbol LegEndpointLabel LegEndpointRegister where
  source := source
  destination := destination
  apart := different
  delimiter := delimiter
  insert := []
  initial := none
  record := id
  read := id
  read_record _ := rfl
  again := again
  after := after

private def legEndpointReverse (outward : Bool) :=
  legEndpointTransfer 0 1 (by decide) (some legEndpointStop) (.reverse outward) (some (.childRecord outward))
private def legEndpointSendSource (outward rootParent : Bool) :=
  legEndpointTransfer (legEndpointSourcePort outward rootParent) 0 (by cases outward <;> cases rootParent <;> decide)
    none (.sourceKey outward rootParent) (some (.keyDivider outward rootParent))
private def legEndpointSendTarget (outward rootParent : Bool) :=
  legEndpointTransfer (legEndpointTargetPort outward rootParent) 0 (by cases outward <;> cases rootParent <;> decide)
    none (.targetKey outward rootParent) none

private def legEndpointProgram : LegEndpointLabel → LegEndpointCode
  | .start => legEndpointPop 0 (legEndpointPop 0 (legEndpointNext (.scan .trial)))
  | .scan field => legEndpointPop 0 <|
      branch (fun seen => decide (seen = some legEndpointInputTally))
        (let again := legEndpointNext (.scan field)
         if field = .root then legEndpointPut 2 legEndpointKeyTally again else again)
        (legEndpointNext (legEndpointAfterField field))
  | .side => legEndpointPop 0 <|
      branch (fun seen => decide (seen = some (legEndpointSide true)))
        (legEndpointNext (.reverse true)) (legEndpointNext (.reverse false))
  | .reverse outward => (legEndpointReverse outward).code
  | .childRecord outward => legEndpointPop 1 (legEndpointNext (.readLabel false outward))
  | .readLabel parent outward => legEndpointPop 1 <|
      branch (fun seen => decide (seen = some legEndpointInputTally))
        (legEndpointPut (if parent then 4 else 3) legEndpointKeyTally (legEndpointNext (.readLabel parent outward)))
        (if parent then legEndpointNext (.clearHistory outward) else
          branch Option.isNone (legEndpointNext (.beginKeys outward true)) (legEndpointNext (.readLabel true outward)))
  | .clearHistory outward => legEndpointPop 1 <|
      branch Option.isSome (legEndpointNext (.clearHistory outward)) (legEndpointNext (.clearRoot outward))
  | .clearRoot outward => legEndpointPop 2 <|
      branch Option.isSome (legEndpointNext (.clearRoot outward)) (legEndpointNext (.beginKeys outward false))
  | .beginKeys outward rootParent => legEndpointPut 0 legEndpointBoundary <|
      legEndpointPut 0 legEndpointKeyEnd (legEndpointNext (.sourceKey outward rootParent))
  | .sourceKey outward rootParent => (legEndpointSendSource outward rootParent).code
  | .keyDivider outward rootParent => legEndpointPut 0 legEndpointKeyEnd (legEndpointNext (.targetKey outward rootParent))
  | .targetKey outward rootParent => (legEndpointSendTarget outward rootParent).code

/-- Read the last two history records and return the route request's directed keys. -/
abbrev steinerUnaryForestScheduledLegEndpointsMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := LegEndpointSymbol
  Λ := LegEndpointLabel
  σ := LegEndpointRegister
  m := legEndpointProgram
  initialState := none
  main := .start

private abbrev LegEndpointHost := steinerUnaryForestScheduledLegEndpointsMachine
private def legEndpointTapes (live history root child parent : List LegEndpointSymbol) : Fin 5 → List LegEndpointSymbol :=
  ![live,history,root,child,parent]
private def legEndpointCfg (label : Option LegEndpointLabel) (live history root child parent : List LegEndpointSymbol) : LegEndpointHost.Cfg :=
  ⟨label,none,legEndpointTapes live history root child parent⟩
private abbrev LegEndpointRun (first last : LegEndpointHost.Cfg) (clock : ℕ) := EvalsToInTime LegEndpointHost.step first (some last) clock
private def legEndpointThen {first middle last : LegEndpointHost.Cfg} {t u : ℕ}
    (a : LegEndpointRun first middle t) (b : LegEndpointRun middle last u) : LegEndpointRun first last (t+u) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b
private def legEndpointTick {a b : LegEndpointHost.Cfg} (step : LegEndpointHost.step a = some b) : LegEndpointRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def legEndpointScanField (field : LegEndpointField) (count : ℕ) (next : List LegEndpointSymbol) (saved : ℕ) :
    LegEndpointRun (legEndpointCfg (some (.scan field)) (List.replicate count legEndpointInputTally++legEndpointFieldEnd::next) [] (legEndpointTallies saved) [] [])
      (legEndpointCfg (some (legEndpointAfterField field)) next [] (legEndpointTallies ((if field = .root then count else 0)+saved)) [] []) (count+1) := by
  induction count generalizing saved with
  | zero =>
    have unchanged : (if field = .root then 0 else 0)+saved = saved := by split <;> omega
    rw [unchanged]
    refine legEndpointTick ?_
    cases field <;> (apply congrArg some; apply congrArg (TM2.Cfg.mk _ none); funext slot; fin_cases slot <;> rfl)
  | succ count ih =>
    let later := List.replicate count legEndpointInputTally++legEndpointFieldEnd::next
    let nextSaved := saved + (if field = .root then 1 else 0)
    have one : LegEndpointRun (legEndpointCfg (some (.scan field)) (legEndpointInputTally::later) [] (legEndpointTallies saved) [] [])
        (legEndpointCfg (some (.scan field)) later [] (legEndpointTallies nextSaved) [] []) 1 := by
      refine legEndpointTick ?_
      cases field <;> (apply congrArg some; apply congrArg (TM2.Cfg.mk _ none); funext slot; fin_cases slot <;> rfl)
    have run := legEndpointThen one (ih nextSaved)
    have added : (if field = .root then count else 0)+nextSaved = (if field = .root then count+1 else 0)+saved := by
      by_cases root : field = .root <;> simp [nextSaved,root,Nat.add_left_comm,Nat.add_comm]
    rw [added] at run
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using run

private def legEndpointHistory (labels : List ℕ) : List LegEndpointSymbol :=
  (encodeSteinerUnaryHistoryRankWords labels).map (legEndpointCoordinate ∘ steinerForestSeedPositionRankWire)

private theorem legEndpointHistory_concat (labels : List ℕ) (last : ℕ) :
    (legEndpointHistory (labels++[last])).reverse = legEndpointRankEnd::(List.replicate last legEndpointInputTally++(legEndpointHistory labels).reverse) := by
  simp only [legEndpointHistory,encodeSteinerUnaryHistoryRankWords,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.reverse_nil,
    List.nil_append,List.cons_append]
  rfl

private theorem legEndpointHistory_tag (labels : List ℕ) (a : LegEndpointSymbol) (present : a ∈ legEndpointHistory labels) : a ≠ legEndpointStop := by
  obtain ⟨token,_,rfl⟩ := List.mem_map.mp present
  intro same
  change (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (steinerForestSeedPositionRankWire token))))))) : LegEndpointSymbol) =
    Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl false))))) at same
  cases (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj same)))))

private theorem legEndpointInput_parts (trial root tier : ℕ) (outward : Bool) (labels : List ℕ)
    (later : List SteinerForestScheduledJobChoiceSymbol) :
    encodeSteinerForestScheduledLegEndpointInput ⟨trial,root,tier,outward,labels⟩ later =
      legEndpointSelected::legEndpointFound::(List.replicate trial legEndpointInputTally++legEndpointFieldEnd::
        (List.replicate root legEndpointInputTally++legEndpointFieldEnd::(List.replicate tier legEndpointInputTally++
          legEndpointFieldEnd::legEndpointSide outward::(legEndpointHistory labels++legEndpointStop::later.map legEndpointJob)))) := by
  let tally : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
  let fieldEnd : SteinerSeedLowCellLookupSymbol := Sum.inl ()
  let side : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some outward))
  have word : encodeSteinerForestSeedLegCoordinates ⟨trial,root,tier,outward,labels⟩ =
      List.replicate trial tally++fieldEnd::(List.replicate root tally++fieldEnd::(List.replicate tier tally++
        fieldEnd::side::(encodeSteinerUnaryHistoryRankWords labels).map steinerForestSeedPositionRankWire)) := by
    cases outward <;> rfl
  rw [encodeSteinerForestScheduledLegEndpointInput,word]
  simp only [legEndpointHistory,List.map_append,List.map_cons,List.map_replicate,List.map_map,List.append_assoc,List.cons_append]
  rfl

private def legEndpointReverseRun (outward : Bool) (labels : List ℕ) (root : ℕ) (later : List LegEndpointSymbol) :
    let word := legEndpointHistory labels
    LegEndpointRun (legEndpointCfg (some (.reverse outward)) (word++legEndpointStop::later) [] (legEndpointTallies root) [] [])
      (legEndpointCfg (some (.childRecord outward)) later word.reverse (legEndpointTallies root) [] []) (word.length+1) := by
  let word := legEndpointHistory labels
  let part := legEndpointReverse outward
  let tapes := legEndpointTapes (word++legEndpointStop::later) [] (legEndpointTallies root) [] []
  have allowed (token : LegEndpointSymbol) (present : token ∈ word) : part.accept (some token) = true := by
    change decide (some token ≠ some legEndpointStop) = true
    exact decide_eq_true (fun same => legEndpointHistory_tag labels token present (Option.some.inj same))
  have run := part.run (host := legEndpointProgram) rfl word (legEndpointStop::later) tapes rfl allowed rfl
  have after : part.afterTapes word (legEndpointStop::later) tapes = legEndpointTapes later word.reverse (legEndpointTallies root) [] [] := by
    change Function.update (Function.update tapes 1 ([]++word.reverse++[])) 0 later = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [after] at run
  exact run

private def legEndpointPreamble (trial root tier : ℕ) (outward : Bool) (labels : List ℕ) (later : List SteinerForestScheduledJobChoiceSymbol) :
    let input := encodeSteinerForestScheduledLegEndpointInput ⟨trial,root,tier,outward,labels⟩ later
    let word := legEndpointHistory labels
    LegEndpointRun (legEndpointCfg (some .start) input [] [] [] [])
      (legEndpointCfg (some (.childRecord outward)) (later.map legEndpointJob) word.reverse (legEndpointTallies root) [] [])
      (trial+root+tier+word.length+6) := by
  let word := legEndpointHistory labels
  let live := word++legEndpointStop::later.map legEndpointJob
  let side := legEndpointSide outward::live
  let tiers := List.replicate tier legEndpointInputTally++legEndpointFieldEnd::side
  let roots := List.replicate root legEndpointInputTally++legEndpointFieldEnd::tiers
  let trials := List.replicate trial legEndpointInputTally++legEndpointFieldEnd::roots
  have start : LegEndpointRun (legEndpointCfg (some .start) (legEndpointSelected::legEndpointFound::trials) [] [] [] [])
      (legEndpointCfg (some (.scan .trial)) trials [] [] [] []) 1 := by
    refine legEndpointTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.scan .trial)) (none : LegEndpointRegister))
    funext slot
    fin_cases slot <;> rfl
  have readTrial := legEndpointScanField .trial trial roots 0
  have readRoot := legEndpointScanField .root root tiers 0
  have readTier := legEndpointScanField .tier tier side root
  simp only [ite_eq_right (show LegEndpointField.tier ≠ .root by decide),Nat.zero_add] at readTier
  have readSide : LegEndpointRun (legEndpointCfg (some .side) side [] (legEndpointTallies root) [] [])
      (legEndpointCfg (some (.reverse outward)) live [] (legEndpointTallies root) [] []) 1 := by
    refine legEndpointTick ?_
    cases outward <;> (apply congrArg some; apply congrArg (TM2.Cfg.mk _ (none : LegEndpointRegister)); funext slot; fin_cases slot <;> rfl)
  have reverse := legEndpointReverseRun outward labels root (later.map legEndpointJob)
  have run := legEndpointThen (legEndpointThen (legEndpointThen (legEndpointThen (legEndpointThen start readTrial) readRoot) readTier) readSide) reverse
  have steps : 1+(trial+1)+(root+1)+(tier+1)+1+(word.length+1) = trial+root+tier+word.length+6 := by omega
  rw [steps] at run
  rw [legEndpointInput_parts]
  exact run

private def legEndpointAfterRead (parent outward : Bool) (rest : List LegEndpointSymbol) : LegEndpointLabel :=
  if parent then .clearHistory outward else if rest.isEmpty then .beginKeys outward true else .readLabel true outward

private def legEndpointReadLabelRun (parent outward : Bool) (count : ℕ) (rest live : List LegEndpointSymbol) (root child saved : ℕ)
    (endOfRecord : rest.head? ≠ some legEndpointInputTally) :
    LegEndpointRun (legEndpointCfg (some (.readLabel parent outward)) (live) (List.replicate count legEndpointInputTally++rest)
        (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies saved))
      (legEndpointCfg (some (legEndpointAfterRead parent outward rest)) live rest.tail (legEndpointTallies root)
        (legEndpointTallies ((if parent then 0 else count)+child)) (legEndpointTallies ((if parent then count else 0)+saved))) (count+1) := by
  induction count generalizing child saved with
  | zero =>
    have childEq : (if parent then 0 else 0)+child = child := by simp
    have parentEq : (if parent then 0 else 0)+saved = saved := by simp
    rw [childEq,parentEq]
    refine legEndpointTick ?_
    apply congrArg some
    change TM2.stepAux (legEndpointProgram (.readLabel parent outward)) none
      (legEndpointTapes live rest (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies saved)) = _
    cases parent <;> cases rest with
    | nil =>
      apply congrArg (TM2.Cfg.mk _ (none : LegEndpointRegister))
      funext slot
      fin_cases slot <;> rfl
    | cons token rest =>
      have stop : decide (some token = some legEndpointInputTally) = false := decide_eq_false endOfRecord
      have read : (legEndpointTapes live (token::rest) (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies saved) 1).head? = some token := rfl
      simp only [legEndpointProgram,legEndpointPop,TM2.stepAux,read,stop,Bool.cond_false,legEndpointNext]
      change _ = legEndpointCfg (some (legEndpointAfterRead _ outward (token::rest))) live rest
        (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies saved)
      apply congrArg (TM2.Cfg.mk _ (none : LegEndpointRegister))
      funext slot
      fin_cases slot <;> rfl
  | succ count ih =>
    let remaining := List.replicate count legEndpointInputTally++rest
    let nextChild := child + (if parent then 0 else 1)
    let nextSaved := saved + (if parent then 1 else 0)
    have step : LegEndpointRun (legEndpointCfg (some (.readLabel parent outward)) live (legEndpointInputTally::remaining)
        (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies saved))
        (legEndpointCfg (some (.readLabel parent outward)) live remaining (legEndpointTallies root) (legEndpointTallies nextChild)
          (legEndpointTallies nextSaved)) 1 := by
      refine legEndpointTick ?_
      cases parent <;> (apply congrArg some; apply congrArg (TM2.Cfg.mk _ (none : LegEndpointRegister)); funext slot; fin_cases slot <;> rfl)
    have run := legEndpointThen step (ih nextChild nextSaved)
    have finalChild : (if parent then 0 else count)+nextChild = (if parent then 0 else count+1)+child := by
      cases parent <;> simp [nextChild,Nat.add_left_comm,Nat.add_comm]
    have finalSaved : (if parent then count else 0)+nextSaved = (if parent then count+1 else 0)+saved := by
      cases parent <;> simp [nextSaved,Nat.add_left_comm,Nat.add_comm]
    rw [finalChild,finalSaved] at run
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using run

private def legEndpointTakeFirstBoundary (outward : Bool) (word live root : List LegEndpointSymbol) :
    LegEndpointRun (legEndpointCfg (some (.childRecord outward)) live (legEndpointRankEnd::word) root [] [])
      (legEndpointCfg (some (.readLabel false outward)) live word root [] []) 1 := by
  refine legEndpointTick ?_
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.readLabel false outward)) (none : LegEndpointRegister))
  funext slot
  fin_cases slot <;> rfl

private def legEndpointClearHistory (outward : Bool) (old live root child parent : List LegEndpointSymbol) :
    LegEndpointRun (legEndpointCfg (some (.clearHistory outward)) live old root child parent)
      (legEndpointCfg (some (.clearRoot outward)) live [] root child parent) (old.length+1) := by
  induction old with
  | nil =>
    refine legEndpointTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.clearRoot outward)) (none : LegEndpointRegister))
    funext slot
    fin_cases slot <;> rfl
  | cons token tail ih =>
    have one : LegEndpointRun (legEndpointCfg (some (.clearHistory outward)) live (token::tail) root child parent)
        (legEndpointCfg (some (.clearHistory outward)) live tail root child parent) 1 := by
      refine legEndpointTick ?_
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.clearHistory outward)) (none : LegEndpointRegister))
      funext slot
      fin_cases slot <;> rfl
    simpa only [List.length_cons,Nat.add_comm] using legEndpointThen one ih

private def legEndpointClearRoot (outward : Bool) (live root child parent : List LegEndpointSymbol) :
    LegEndpointRun (legEndpointCfg (some (.clearRoot outward)) live [] root child parent)
      (legEndpointCfg (some (.beginKeys outward false)) live [] [] child parent) (root.length+1) := by
  induction root with
  | nil =>
    refine legEndpointTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.beginKeys outward false)) (none : LegEndpointRegister))
    funext slot
    fin_cases slot <;> rfl
  | cons token tail ih =>
    have one : LegEndpointRun (legEndpointCfg (some (.clearRoot outward)) live [] (token::tail) child parent)
        (legEndpointCfg (some (.clearRoot outward)) live [] tail child parent) 1 := by
      refine legEndpointTick ?_
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.clearRoot outward)) (none : LegEndpointRegister))
      funext slot
      fin_cases slot <;> rfl
    simpa only [List.length_cons,Nat.add_comm] using legEndpointThen one ih

private def legEndpointKeyCfg (label : Option LegEndpointLabel) (outward rootParent : Bool) (live source target : List LegEndpointSymbol) : LegEndpointHost.Cfg :=
  let parent := if outward then source else target
  let child := if outward then target else source
  legEndpointCfg label live [] (if rootParent then parent else []) child (if rootParent then [] else parent)

private def legEndpointEmitKeys (outward rootParent : Bool) (parent child : ℕ) (live : List LegEndpointSymbol) :
    let source := legEndpointTallies (if outward then parent else child)
    let target := legEndpointTallies (if outward then child else parent)
    let result := target++legEndpointKeyEnd::(source++legEndpointKeyEnd::legEndpointBoundary::live)
    LegEndpointRun (legEndpointCfg (some (.beginKeys outward rootParent)) live [] (if rootParent then legEndpointTallies parent else [])
        (legEndpointTallies child) (if rootParent then [] else legEndpointTallies parent))
      (legEndpointCfg none result [] [] [] []) (parent+child+4) := by
  let source := legEndpointTallies (if outward then parent else child)
  let target := legEndpointTallies (if outward then child else parent)
  let ready := legEndpointKeyEnd::legEndpointBoundary::live
  let halfway := source++ready
  let more := legEndpointKeyEnd::halfway
  let result := target++more
  let cfg := fun label word src dst => legEndpointKeyCfg label outward rootParent word src dst
  have first : LegEndpointRun (cfg (some (.beginKeys outward rootParent)) live source target)
      (cfg (some (.sourceKey outward rootParent)) ready source target) 1 := by
    refine legEndpointTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.sourceKey outward rootParent)) (none : LegEndpointRegister))
    funext port
    fin_cases port <;> rfl
  let src := legEndpointSendSource outward rootParent
  have sourceWord : (cfg (some (.sourceKey outward rootParent)) ready source target).stk src.source = source := by
    cases outward <;> cases rootParent <;> rfl
  have sourceAfter : src.afterTapes source [] (cfg (some (.sourceKey outward rootParent)) ready source target).stk =
      (cfg (some (.keyDivider outward rootParent)) halfway [] target).stk := by
    change Function.update (Function.update (cfg (some (.sourceKey outward rootParent)) ready source target).stk 0
      ([]++source.reverse++ready)) (legEndpointSourcePort outward rootParent) [] = _
    have order : source.reverse = source := List.reverse_replicate
    rw [order,List.nil_append]
    cases outward <;> cases rootParent <;> (funext port; fin_cases port <;> rfl)
  have sendSource := src.runAll (host := legEndpointProgram) rfl source _ sourceWord rfl
  rw [sourceAfter] at sendSource
  have divider : LegEndpointRun (cfg (some (.keyDivider outward rootParent)) halfway [] target)
      (cfg (some (.targetKey outward rootParent)) more [] target) 1 := by
    refine legEndpointTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LegEndpointLabel.targetKey outward rootParent)) (none : LegEndpointRegister))
    funext port
    fin_cases port <;> rfl
  let dst := legEndpointSendTarget outward rootParent
  have targetWord : (cfg (some (.targetKey outward rootParent)) more [] target).stk dst.source = target := by
    cases outward <;> cases rootParent <;> rfl
  have targetAfter : dst.afterTapes target [] (cfg (some (.targetKey outward rootParent)) more [] target).stk =
      (legEndpointCfg none result [] [] [] []).stk := by
    change Function.update (Function.update (cfg (some (.targetKey outward rootParent)) more [] target).stk 0
      ([]++target.reverse++more)) (legEndpointTargetPort outward rootParent) [] = _
    have order : target.reverse = target := List.reverse_replicate
    rw [order,List.nil_append]
    cases outward <;> cases rootParent <;> (funext port; fin_cases port <;> rfl)
  have sendTarget := dst.runAll (host := legEndpointProgram) rfl target _ targetWord rfl
  rw [targetAfter] at sendTarget
  have run := legEndpointThen (legEndpointThen (legEndpointThen first sendSource) divider) sendTarget
  have steps : 1+(source.length+1)+1+(target.length+1) = parent+child+4 := by
    cases outward <;> simp only [source,target,List.length_replicate,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [steps] at run
  have initial : cfg (some (.beginKeys outward rootParent)) live source target =
      legEndpointCfg (some (.beginKeys outward rootParent)) live [] (if rootParent then legEndpointTallies parent else [])
        (legEndpointTallies child) (if rootParent then [] else legEndpointTallies parent) := by
    cases outward <;> rfl
  rw [initial] at run
  exact run

private theorem legEndpointHistory_size (labels : List ℕ) (last : ℕ) :
    (legEndpointHistory (labels++[last])).length = last+1+(legEndpointHistory labels).length := by
  have shape := congrArg List.length (legEndpointHistory_concat labels last)
  simp only [List.length_reverse,List.length_cons,List.length_append,List.length_replicate] at shape
  omega

private theorem legEndpointHistory_end (labels : List ℕ) : (legEndpointHistory labels).reverse.head? ≠ some legEndpointInputTally := by
  by_cases empty : labels = []
  · subst labels
    decide
  · obtain ⟨earlier,last,rfl⟩ : ∃ earlier last, labels = earlier++[last] :=
      ⟨labels.dropLast,labels.getLast empty,(List.dropLast_append_getLast empty).symm⟩
    rw [legEndpointHistory_concat,List.head?_cons]
    decide

private theorem legEndpointLabels_concat (trial root tier : ℕ) (outward : Bool) (earlier : List ℕ) (child : ℕ) :
    let parent := (root::earlier).getLast (List.cons_ne_nil _ _)
    steinerForestScheduledLegEndpoints ⟨trial,root,tier,outward,earlier++[child]⟩ =
      (if outward then (parent,child) else (child,parent)) := by
  simp only [steinerForestScheduledLegEndpoints,List.dropLast_concat,← List.cons_append,List.getLast_concat]

private def legEndpointReadKeys (trial root tier : ℕ) (outward : Bool) (labels : List ℕ) (later : List SteinerForestScheduledJobChoiceSymbol)
    (hasHistory : labels ≠ []) :
    let word := legEndpointHistory labels
    let result := steinerForestScheduledLegEndpointAnswer ⟨trial,root,tier,outward,labels⟩ later
    LegEndpointRun (legEndpointCfg (some (.childRecord outward)) (later.map legEndpointJob) word.reverse (legEndpointTallies root) [] [])
      (legEndpointCfg none result [] [] [] []) (2*word.length+root+9) := by
  let earlier := labels.dropLast
  let child := labels.getLast hasHistory
  have finalRecord : labels = earlier++[child] := (List.dropLast_append_getLast hasHistory).symm
  let live := later.map legEndpointJob
  dsimp only
  by_cases once : earlier = []
  · rw [finalRecord,once,legEndpointHistory_concat]
    let rest := ([] : List LegEndpointSymbol)
    have first := legEndpointTakeFirstBoundary outward (List.replicate child legEndpointInputTally++rest) live (legEndpointTallies root)
    have read := legEndpointReadLabelRun false outward child rest live root 0 0 (by decide)
    have emit := legEndpointEmitKeys outward true root child live
    have run := legEndpointThen (legEndpointThen first read) emit
    have out : steinerForestScheduledLegEndpointAnswer ⟨trial,root,tier,outward,[]++[child]⟩ later =
        legEndpointTallies (if outward then child else root)++legEndpointKeyEnd::
          (legEndpointTallies (if outward then root else child)++legEndpointKeyEnd::legEndpointBoundary::live) := by
      simp only [steinerForestScheduledLegEndpointAnswer,legEndpointLabels_concat,List.getLast_singleton]
      cases outward <;> rfl
    rw [out]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    have size := legEndpointHistory_size ([] : List ℕ) child
    omega
  · let older := earlier.dropLast
    let parent := earlier.getLast once
    have parentRecord : earlier = older++[parent] := (List.dropLast_append_getLast once).symm
    rw [finalRecord,parentRecord,legEndpointHistory_concat,legEndpointHistory_concat]
    let old := (legEndpointHistory older).reverse
    let parentWord := List.replicate parent legEndpointInputTally++old
    let childTail := legEndpointRankEnd::parentWord
    have first := legEndpointTakeFirstBoundary outward (List.replicate child legEndpointInputTally++childTail) live (legEndpointTallies root)
    have childEnds : childTail.head? ≠ some legEndpointInputTally := by
      change some legEndpointRankEnd ≠ some legEndpointInputTally
      decide
    have readChild := legEndpointReadLabelRun false outward child childTail live root 0 0 childEnds
    have readParent := legEndpointReadLabelRun true outward parent old live root child 0 (legEndpointHistory_end older)
    have clearHistory := legEndpointClearHistory outward old.tail live (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies parent)
    have clearRoot := legEndpointClearRoot outward live (legEndpointTallies root) (legEndpointTallies child) (legEndpointTallies parent)
    have emit := legEndpointEmitKeys outward false parent child live
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,Nat.add_zero] at readChild readParent
    have run := legEndpointThen (legEndpointThen (legEndpointThen (legEndpointThen (legEndpointThen first readChild) readParent) clearHistory) clearRoot) emit
    have out : steinerForestScheduledLegEndpointAnswer ⟨trial,root,tier,outward,(older++[parent])++[child]⟩ later =
        legEndpointTallies (if outward then child else parent)++legEndpointKeyEnd::
          (legEndpointTallies (if outward then parent else child)++legEndpointKeyEnd::legEndpointBoundary::live) := by
      simp only [steinerForestScheduledLegEndpointAnswer,legEndpointLabels_concat,← List.cons_append,List.getLast_concat]
      cases outward <;> rfl
    rw [out]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    have olderSize : old.tail.length ≤ (legEndpointHistory older).length := by
      have fits : old.tail.length ≤ old.length := by cases old <;> simp
      simpa only [old,List.length_reverse] using fits
    have size := legEndpointHistory_size (older++[parent]) child
    have subSize := legEndpointHistory_size older parent
    simp only [List.length_replicate]
    omega

/-- The native parser reads the original selected leg and returns its exact directed keys and raw continuation. -/
def steinerUnaryForestScheduledLegEndpointsMachine_run (coords : SteinerForestSeedLegCoordinates)
    (later : List SteinerForestScheduledJobChoiceSymbol) (hasHistory : coords.labels ≠ []) :
    let raw := encodeSteinerForestScheduledLegEndpointInput coords later
    TM2OutputsInTime steinerUnaryForestScheduledLegEndpointsMachine raw (some (steinerForestScheduledLegEndpointAnswer coords later)) (4*raw.length+15) := by
  obtain ⟨trial,root,tier,outward,labels⟩ := coords
  let raw := encodeSteinerForestScheduledLegEndpointInput ⟨trial,root,tier,outward,labels⟩ later
  let out := steinerForestScheduledLegEndpointAnswer ⟨trial,root,tier,outward,labels⟩ later
  have pre := legEndpointPreamble trial root tier outward labels later
  have keys := legEndpointReadKeys trial root tier outward labels later hasHistory
  have run := legEndpointThen pre keys
  have start : legEndpointCfg (some .start) raw [] [] [] [] = initList LegEndpointHost raw := by
    apply congrArg (TM2.Cfg.mk (some LegEndpointLabel.start) (none : LegEndpointRegister))
    funext slot
    fin_cases slot <;> rfl
  have stop : legEndpointCfg none out [] [] [] [] = haltList LegEndpointHost out := by
    apply congrArg (TM2.Cfg.mk (none : Option LegEndpointLabel) (none : LegEndpointRegister))
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at run
  have size : raw.length = trial+root+tier+(legEndpointHistory labels).length+later.length+7 := by
    dsimp only [raw]
    rw [legEndpointInput_parts]
    simp only [List.length_cons,List.length_append,List.length_replicate,List.length_map]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change trial+root+tier+(legEndpointHistory labels).length+6+(2*(legEndpointHistory labels).length+root+9) ≤ 4*raw.length+15
  omega

/-- A selected original job arrives directly in the endpoint parser's input alphabet. -/
def steinerUnaryForestScheduledLegEndpointsMachine_run_original (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob)
    (nonempty : (steinerForestScheduledTierCoordinates h G job member).labels ≠ []) :
    let coords := steinerForestScheduledTierCoordinates h G job member
    let later := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map legEndpointRow
    let raw := (steinerForestScheduledJobChoiceAnswer h (.decided true) coords ⟨n,job::rest⟩).map legEndpointJob
    TM2OutputsInTime steinerUnaryForestScheduledLegEndpointsMachine raw (some (steinerForestScheduledLegEndpointAnswer coords later)) (4*raw.length+15) := by
  intro coords later raw
  dsimp only [raw]
  rw [← encodeSteinerForestScheduledLegEndpointInput_original h G job member rest nonempty]
  exact steinerUnaryForestScheduledLegEndpointsMachine_run coords later nonempty

end OnlineReachabilityPreservers
