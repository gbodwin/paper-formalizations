import OnlineReachabilityPreservers.SteinerUnaryForestRequestFreeMachine
import OnlineReachabilityPreservers.SteinerUnaryForestTerminalRankMachine

/-! Frame all native request inputs from a single copy of the original dimensions and terminals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The free-row alphabet, with an outer delimiter and the nested rank and attachment symbols. -/
abbrev SteinerForestRequestFramesSymbol := Unit ⊕ SteinerForestPriceFramesSymbol

private instance : DecidableEq SteinerForestRequestFramesSymbol := by
  haveI : DecidableEq SteinerForestPriceFramesSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ SteinerForestArcPriceSymbol))
  unfold SteinerForestRequestFramesSymbol
  infer_instance

private def forestRequestBoundary : SteinerForestRequestFramesSymbol := Sum.inl ()
private def forestRequestInner (value : Option Bool) : SteinerForestRequestFramesSymbol :=
  Sum.inr (steinerForestPriceFramesRowSymbol value)

/-- Embed the original unary bits and the stored zero-price verdicts. -/
def steinerForestRequestFramesBit (value : Bool) : SteinerForestRequestFramesSymbol := forestRequestInner (some value)

private abbrev forestRequestTally := steinerForestRequestFramesBit true
private abbrev forestRequestFalse := steinerForestRequestFramesBit false
private abbrev forestRequestUnary (value : ℕ) := List.replicate value forestRequestTally
private def forestRequestInnerBoundary : SteinerForestRequestFramesSymbol := Sum.inr (Sum.inl ())
private def forestRequestRankEnd : SteinerForestRequestFramesSymbol := forestRequestInner none

/-- Height, vertex count, source and sink are supplied once, followed by the stored intrinsic flags. -/
def encodeSteinerUnaryForestRequestFrames (height vertices : ℕ) (request : Fin vertices × Fin vertices)
    (flags : List Bool) : List SteinerForestRequestFramesSymbol :=
  forestRequestUnary height++forestRequestBoundary::(forestRequestUnary vertices++forestRequestBoundary::
    (forestRequestUnary request.1.val++forestRequestBoundary::(forestRequestUnary request.2.val++
      forestRequestBoundary::flags.map steinerForestRequestFramesBit)))

/-- The two unary terminal rank inputs, followed by the exact free-row input. -/
def steinerUnaryForestRequestFramesAnswer (height vertices : ℕ) (request : Fin vertices × Fin vertices)
    (flags : List Bool) : List SteinerForestRequestFramesSymbol :=
  (encodeSteinerUnaryForestTerminalRank height vertices false request.1.val).map steinerForestRequestFramesBit++
    forestRequestBoundary::((encodeSteinerUnaryForestTerminalRank height vertices true request.2.val).map steinerForestRequestFramesBit++
      forestRequestBoundary::encodeSteinerUnaryForestRequestFreeFields height vertices request flags)

private inductive RequestFramesField where
  | height | vertices | repeatHeight | source | target
  deriving DecidableEq

private instance : Fintype RequestFramesField where
  elems := {.height,.vertices,.repeatHeight,.source,.target}
  complete field := by cases field <;> decide

private inductive RequestFramesLabel where
  | start | read (field : RequestFramesField)
  | reverseFlags | packFlags | packExit | packEntry | packCard | packTarget | packSource
  deriving Fintype

private abbrev RequestFramesCode := StackMachineTag.Program (Fin 8) SteinerForestRequestFramesSymbol
  RequestFramesLabel (Option SteinerForestRequestFramesSymbol)
private abbrev RequestFramesTapes := Fin 8 → List SteinerForestRequestFramesSymbol

private def requestFramesNext (label : RequestFramesLabel) : RequestFramesCode := load (fun _ => none) (goto fun _ => label)
private def requestFramesPush (port : Fin 8) (value : SteinerForestRequestFramesSymbol) (rest : RequestFramesCode) : RequestFramesCode :=
  push port (fun _ => value) rest

private def requestFramesInputPort : RequestFramesField → Fin 8
  | .repeatHeight => 6
  | _ => 0

private def requestFramesReadTally (field : RequestFramesField) : RequestFramesCode :=
  let next := requestFramesNext (.read field)
  match field with
  | .height => requestFramesPush 1 forestRequestTally <| requestFramesPush 2 forestRequestTally <|
    requestFramesPush 3 forestRequestTally <| requestFramesPush 4 forestRequestTally <|
    requestFramesPush 5 forestRequestTally <| requestFramesPush 6 forestRequestTally next
  | .vertices => requestFramesPush 1 forestRequestTally <| requestFramesPush 2 forestRequestTally <|
    requestFramesPush 3 forestRequestTally <| requestFramesPush 4 forestRequestTally <| requestFramesPush 5 forestRequestTally next
  | .repeatHeight => requestFramesPush 4 forestRequestTally <| requestFramesPush 5 forestRequestTally next
  | .source => requestFramesPush 2 forestRequestTally <| requestFramesPush 4 forestRequestTally next
  | .target => requestFramesPush 3 forestRequestTally <| requestFramesPush 5 forestRequestTally next

private def requestFramesReadEnd : RequestFramesField → RequestFramesCode
  | .height => requestFramesPush 1 forestRequestFalse <| requestFramesPush 2 forestRequestFalse <|
    requestFramesPush 3 forestRequestFalse <| requestFramesPush 4 forestRequestFalse <|
    requestFramesPush 5 forestRequestFalse (requestFramesNext (.read .vertices))
  | .vertices => requestFramesPush 2 forestRequestFalse <| requestFramesPush 3 forestRequestFalse <|
    requestFramesPush 4 forestRequestInnerBoundary <| requestFramesPush 4 forestRequestFalse <|
    requestFramesPush 5 forestRequestInnerBoundary <| requestFramesPush 5 forestRequestTally (requestFramesNext (.read .repeatHeight))
  | .repeatHeight => requestFramesPush 4 forestRequestRankEnd <| requestFramesPush 5 forestRequestRankEnd (requestFramesNext (.read .source))
  | .source => requestFramesPush 4 forestRequestRankEnd (requestFramesNext (.read .target))
  | .target => requestFramesPush 5 forestRequestRankEnd (requestFramesNext .reverseFlags)

private def requestFramesMove (source destination : Fin 8) (apart : source ≠ destination)
    (insert : List SteinerForestRequestFramesSymbol) (again : RequestFramesLabel) (after : Option RequestFramesLabel) :
    StackPrefixMove (Fin 8) SteinerForestRequestFramesSymbol RequestFramesLabel (Option SteinerForestRequestFramesSymbol) where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := insert
  again := again
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def requestFramesReverseFlags := requestFramesMove 0 6 (by decide) [] .reverseFlags (some .packFlags)
private def requestFramesPackFlags := requestFramesMove 6 7 (by decide) [forestRequestBoundary] .packFlags (some .packExit)
private def requestFramesPackExit := requestFramesMove 5 7 (by decide) [forestRequestBoundary] .packExit (some .packEntry)
private def requestFramesPackEntry := requestFramesMove 4 7 (by decide) [forestRequestBoundary] .packEntry (some .packCard)
private def requestFramesPackCard := requestFramesMove 1 7 (by decide) [forestRequestBoundary] .packCard (some .packTarget)
private def requestFramesPackTarget := requestFramesMove 3 7 (by decide) [forestRequestBoundary] .packTarget (some .packSource)
private def requestFramesPackSource := requestFramesMove 2 7 (by decide) [] .packSource none

private def requestFramesProgram : RequestFramesLabel → RequestFramesCode
  | .start => requestFramesPush 2 forestRequestFalse <| requestFramesPush 3 forestRequestTally (requestFramesNext (.read .height))
  | .read field => pop (requestFramesInputPort field) (fun _ value => value) <|
    branch (fun r => decide (r = some forestRequestTally)) (requestFramesReadTally field) (requestFramesReadEnd field)
  | .reverseFlags => requestFramesReverseFlags.code
  | .packFlags => requestFramesPackFlags.code
  | .packExit => requestFramesPackExit.code
  | .packEntry => requestFramesPackEntry.code
  | .packCard => requestFramesPackCard.code
  | .packTarget => requestFramesPackTarget.code
  | .packSource => requestFramesPackSource.code

/-- Read the original fields once and make all framed inputs in the native alphabet. -/
abbrev steinerUnaryForestRequestFramesMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 7
  Γ _ := SteinerForestRequestFramesSymbol
  Λ := RequestFramesLabel
  σ := Option SteinerForestRequestFramesSymbol
  m := requestFramesProgram
  main := .start
  initialState := none

private structure RequestFramesWords where
  raw : List SteinerForestRequestFramesSymbol := []
  card : List SteinerForestRequestFramesSymbol := []
  rankSource : List SteinerForestRequestFramesSymbol := []
  rankTarget : List SteinerForestRequestFramesSymbol := []
  entry : List SteinerForestRequestFramesSymbol := []
  exit : List SteinerForestRequestFramesSymbol := []
  scratch : List SteinerForestRequestFramesSymbol := []
  output : List SteinerForestRequestFramesSymbol := []

private def requestFramesTapes (words : RequestFramesWords) : RequestFramesTapes :=
  ![words.raw,words.card,words.rankSource,words.rankTarget,words.entry,words.exit,words.scratch,words.output]

private def requestFramesCfg (label : Option RequestFramesLabel) (words : RequestFramesWords) :
    steinerUnaryForestRequestFramesMachine.Cfg := ⟨label,none,requestFramesTapes words⟩

private abbrev RequestFramesRun (a b : steinerUnaryForestRequestFramesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRequestFramesMachine.step a (some b) clock

private def requestFramesOne {a b : steinerUnaryForestRequestFramesMachine.Cfg}
    (step : steinerUnaryForestRequestFramesMachine.step a = some b) : RequestFramesRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def requestFramesThen {a b c : steinerUnaryForestRequestFramesMachine.Cfg} {x y : ℕ}
    (first : RequestFramesRun a b x) (next : RequestFramesRun b c y) : RequestFramesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def requestFramesWithin {a b : steinerUnaryForestRequestFramesMachine.Cfg} {x y : ℕ}
    (run : RequestFramesRun a b x) (fits : x ≤ y) : RequestFramesRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem requestFramesCfg_ext {a b : steinerUnaryForestRequestFramesMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private def requestFramesSetInput (field : RequestFramesField) (input : List SteinerForestRequestFramesSymbol)
    (words : RequestFramesWords) : RequestFramesWords :=
  match field with
  | .repeatHeight => {words with scratch := input}
  | _ => {words with raw := input}

private def requestFramesPushTallies (field : RequestFramesField) (count : ℕ) (words : RequestFramesWords) : RequestFramesWords :=
  let W := forestRequestUnary count
  match field with
  | .height => {words with
      card := W++words.card, rankSource := W++words.rankSource, rankTarget := W++words.rankTarget,
      entry := W++words.entry, exit := W++words.exit, scratch := W++words.scratch}
  | .vertices => {words with
      card := W++words.card, rankSource := W++words.rankSource, rankTarget := W++words.rankTarget,
      entry := W++words.entry, exit := W++words.exit}
  | .repeatHeight => {words with entry := W++words.entry, exit := W++words.exit}
  | .source => {words with rankSource := W++words.rankSource, entry := W++words.entry}
  | .target => {words with rankTarget := W++words.rankTarget, exit := W++words.exit}

private def requestFramesAfter : RequestFramesField → RequestFramesLabel
  | .height => .read .vertices
  | .vertices => .read .repeatHeight
  | .repeatHeight => .read .source
  | .source => .read .target
  | .target => .reverseFlags

private def requestFramesEndInput (field : RequestFramesField) (suffix : List SteinerForestRequestFramesSymbol) :
    List SteinerForestRequestFramesSymbol :=
  match field with | .repeatHeight => [] | _ => forestRequestBoundary::suffix

private def requestFramesPushBoundary (field : RequestFramesField) (words : RequestFramesWords) : RequestFramesWords :=
  match field with
  | .height => {words with
      card := forestRequestFalse::words.card, rankSource := forestRequestFalse::words.rankSource,
      rankTarget := forestRequestFalse::words.rankTarget, entry := forestRequestFalse::words.entry,
      exit := forestRequestFalse::words.exit}
  | .vertices => {words with
      rankSource := forestRequestFalse::words.rankSource, rankTarget := forestRequestFalse::words.rankTarget,
      entry := forestRequestFalse::forestRequestInnerBoundary::words.entry,
      exit := forestRequestTally::forestRequestInnerBoundary::words.exit}
  | .repeatHeight => {words with entry := forestRequestRankEnd::words.entry, exit := forestRequestRankEnd::words.exit}
  | .source => {words with entry := forestRequestRankEnd::words.entry}
  | .target => {words with exit := forestRequestRankEnd::words.exit}

private theorem requestFramesStartStep (word : List SteinerForestRequestFramesSymbol) :
    steinerUnaryForestRequestFramesMachine.step (requestFramesCfg (some .start) {raw := word}) =
      some (requestFramesCfg (some (.read .height)) {raw := word,rankSource := [forestRequestFalse],rankTarget := [forestRequestTally]}) := by
  apply congrArg some
  apply requestFramesCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem requestFramesTallyStep (field : RequestFramesField) (word : List SteinerForestRequestFramesSymbol) (words : RequestFramesWords) :
    steinerUnaryForestRequestFramesMachine.step
      (requestFramesCfg (some (.read field)) (requestFramesSetInput field (forestRequestTally::word) words)) =
      some (requestFramesCfg (some (.read field)) (requestFramesSetInput field word (requestFramesPushTallies field 1 words))) := by
  cases field <;> apply congrArg some <;> apply requestFramesCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem requestFramesBoundaryStep (field : RequestFramesField) (suffix : List SteinerForestRequestFramesSymbol)
    (words : RequestFramesWords) :
    steinerUnaryForestRequestFramesMachine.step
      (requestFramesCfg (some (.read field)) (requestFramesSetInput field (requestFramesEndInput field suffix) words)) =
      some (requestFramesCfg (some (requestFramesAfter field))
        (requestFramesSetInput field (requestFramesEndInput field suffix).tail (requestFramesPushBoundary field words))) := by
  cases field <;> apply congrArg some <;> apply requestFramesCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem requestFramesPushTallies_succ (field : RequestFramesField) (count : ℕ) (words : RequestFramesWords) :
    requestFramesPushTallies field count (requestFramesPushTallies field 1 words) = requestFramesPushTallies field (count+1) words := by
  have append (rest : List SteinerForestRequestFramesSymbol) :
      forestRequestUnary count++(forestRequestUnary 1++rest) = forestRequestUnary (count+1)++rest := by
    unfold forestRequestUnary
    rw [← List.append_assoc,List.replicate_add]
  cases field <;> simp only [requestFramesPushTallies,append]

private def requestFramesRead (field : RequestFramesField) (count : ℕ) (suffix : List SteinerForestRequestFramesSymbol)
    (words : RequestFramesWords) :
    let ending := requestFramesEndInput field suffix
    RequestFramesRun (requestFramesCfg (some (.read field)) (requestFramesSetInput field (forestRequestUnary count++ending) words))
      (requestFramesCfg (some (requestFramesAfter field))
        (requestFramesSetInput field ending.tail (requestFramesPushBoundary field (requestFramesPushTallies field count words)))) (count+1) := by
  let ending := requestFramesEndInput field suffix
  induction count generalizing words with
  | zero =>
    cases field <;> simpa only [forestRequestUnary,List.replicate_zero,List.nil_append,requestFramesPushTallies] using
      requestFramesOne (requestFramesBoundaryStep _ suffix words)
  | succ count ih =>
    have step := requestFramesOne (requestFramesTallyStep field (forestRequestUnary count++ending) words)
    have next := ih (requestFramesPushTallies field 1 words)
    rw [requestFramesPushTallies_succ] at next
    exact requestFramesWithin (requestFramesThen step next) (by omega)

private theorem requestFramesRankWord (h n terminal : ℕ) (outward : Bool) :
    (encodeSteinerUnaryForestTerminalRank h n outward terminal).map steinerForestRequestFramesBit =
      steinerForestRequestFramesBit outward::(forestRequestUnary h++forestRequestFalse::
        (forestRequestUnary n++forestRequestFalse::forestRequestUnary terminal)) := by
  change (outward::((List.replicate h true++false::List.replicate n true)++false::List.replicate terminal true)).map
    steinerForestRequestFramesBit = _
  simp only [List.map_cons,List.map_append,List.map_replicate,List.append_assoc,List.cons_append]

private theorem requestFramesCardWord (h n : ℕ) :
    (encodeSteinerUnaryForestCardinality h n).map forestRequestInner =
      forestRequestUnary h++forestRequestFalse::forestRequestUnary n := by
  change ((List.replicate h true++false::List.replicate n true).map some).map forestRequestInner = _
  simp only [List.map_cons,List.map_append,List.map_replicate]
  rfl

private theorem requestFramesAttachmentWord (h n : ℕ) (outward : Bool) (terminal : Fin n) :
    (encodeSteinerUnaryForestAttachmentColumn ⟨n,h,outward,terminal⟩).map (Sum.inr : _ → SteinerForestRequestFramesSymbol) =
      forestRequestUnary h++forestRequestFalse::(forestRequestUnary n++forestRequestInnerBoundary::
        (steinerForestRequestFramesBit outward::(forestRequestUnary h++forestRequestRankEnd::
          (forestRequestUnary terminal.val++[forestRequestRankEnd])))) := by
  let source : List SteinerForestArcHeaderSymbol := Sum.inr (some outward)::
    (List.replicate h (Sum.inr (some true))++Sum.inr none::(List.replicate terminal.val (Sum.inr (some true))++[Sum.inr none]))
  change (((encodeSteinerUnaryForestCardinality h n).map steinerForestPriceFramesRowSymbol)++
    Sum.inl ()::(source.map (fun s => Sum.inr (embedSteinerUnaryForestRankSymbol s)))).map Sum.inr = _
  rw [List.map_append,List.map_cons]
  have card : ((encodeSteinerUnaryForestCardinality h n).map steinerForestPriceFramesRowSymbol).map
      (Sum.inr : _ → SteinerForestRequestFramesSymbol) = forestRequestUnary h++forestRequestFalse::forestRequestUnary n := by
    rw [List.map_map]
    exact requestFramesCardWord h n
  rw [card]
  simp only [source,List.map_append,List.map_cons,List.map_replicate,List.map_nil,List.append_assoc,List.cons_append]
  rfl

private def requestFramesArchives (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) : RequestFramesWords where
  raw := flags.map steinerForestRequestFramesBit
  card := ((encodeSteinerUnaryForestCardinality h n).map forestRequestInner).reverse
  rankSource := ((encodeSteinerUnaryForestTerminalRank h n false request.1.val).map steinerForestRequestFramesBit).reverse
  rankTarget := ((encodeSteinerUnaryForestTerminalRank h n true request.2.val).map steinerForestRequestFramesBit).reverse
  entry := ((encodeSteinerUnaryForestAttachmentColumn ⟨n,h,false,request.1⟩).map Sum.inr).reverse
  exit := ((encodeSteinerUnaryForestAttachmentColumn ⟨n,h,true,request.2⟩).map Sum.inr).reverse

private def requestFramesReadState (field : RequestFramesField) (count : ℕ) (suffix : List SteinerForestRequestFramesSymbol)
    (words : RequestFramesWords) : RequestFramesWords :=
  requestFramesSetInput field (requestFramesEndInput field suffix).tail
    (requestFramesPushBoundary field (requestFramesPushTallies field count words))

private def requestFramesPrepare (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    RequestFramesRun
      (requestFramesCfg (some .start) {raw := encodeSteinerUnaryForestRequestFrames h n request flags})
      (requestFramesCfg (some .reverseFlags) (requestFramesArchives h n request flags))
      (2*h+n+request.1.val+request.2.val+6) := by
  let raw := encodeSteinerUnaryForestRequestFrames h n request flags
  let H := forestRequestUnary h
  let N := forestRequestUnary n
  let S := forestRequestUnary request.1.val
  let T := forestRequestUnary request.2.val
  let Z := flags.map steinerForestRequestFramesBit
  let Tfield := T++forestRequestBoundary::Z
  let Sfield := S++forestRequestBoundary::Tfield
  let Nfield := N++forestRequestBoundary::Sfield
  let seed : RequestFramesWords := {rankSource := [forestRequestFalse],rankTarget := [forestRequestTally]}
  let heightWords := requestFramesReadState .height h Nfield seed
  let vertexWords := requestFramesReadState .vertices n Sfield heightWords
  let repeatWords := requestFramesReadState .repeatHeight h [] vertexWords
  let sourceWords := requestFramesReadState .source request.1.val Tfield repeatWords
  let targetWords := requestFramesReadState .target request.2.val Z sourceWords
  have first := requestFramesOne (requestFramesStartStep raw)
  have heightRun := requestFramesRead .height h Nfield seed
  have vertexRun := requestFramesRead .vertices n Sfield heightWords
  have repeatRun := requestFramesRead .repeatHeight h [] vertexWords
  have haveHeight : requestFramesSetInput .repeatHeight
      (forestRequestUnary h++requestFramesEndInput .repeatHeight []) vertexWords = vertexWords := by
    simp only [vertexWords,heightWords,requestFramesReadState,requestFramesSetInput,requestFramesEndInput,
      requestFramesPushTallies,requestFramesPushBoundary,seed,List.append_nil]
  change RequestFramesRun (requestFramesCfg (some (.read .repeatHeight))
    (requestFramesSetInput .repeatHeight (forestRequestUnary h++requestFramesEndInput .repeatHeight []) vertexWords))
    (requestFramesCfg (some (.read .source)) repeatWords) (h+1) at repeatRun
  rw [haveHeight] at repeatRun
  have sourceRun := requestFramesRead .source request.1.val Tfield repeatWords
  have targetRun := requestFramesRead .target request.2.val Z sourceWords
  have firstTwo := requestFramesThen (requestFramesThen first heightRun) vertexRun
  have terminals := requestFramesThen (requestFramesThen repeatRun sourceRun) targetRun
  have run := requestFramesThen firstTwo terminals
  change RequestFramesRun (requestFramesCfg (some .start) {raw := raw}) (requestFramesCfg (some .reverseFlags) targetWords) _ at run
  have correct : targetWords = requestFramesArchives h n request flags := by
    simp only [targetWords,sourceWords,repeatWords,vertexWords,heightWords,requestFramesReadState,requestFramesSetInput,
      requestFramesEndInput,requestFramesPushTallies,requestFramesPushBoundary,
      seed,List.tail_cons,List.tail_nil,List.append_nil,requestFramesArchives,requestFramesCardWord,requestFramesRankWord,
      requestFramesAttachmentWord,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,steinerForestRequestFramesBit,Z]
    rfl
  rw [correct] at run
  exact requestFramesWithin run (by omega)

private theorem requestFramesFreeWord (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    encodeSteinerUnaryForestRequestFreeFields h n request flags =
      (encodeSteinerUnaryForestCardinality h n).map forestRequestInner++forestRequestBoundary::
        ((encodeSteinerUnaryForestAttachmentColumn ⟨n,h,false,request.1⟩).map Sum.inr++forestRequestBoundary::
          ((encodeSteinerUnaryForestAttachmentColumn ⟨n,h,true,request.2⟩).map Sum.inr++forestRequestBoundary::
            flags.map steinerForestRequestFramesBit)) := rfl

private def requestFramesMoveRun
    (part : StackPrefixMove (Fin 8) SteinerForestRequestFramesSymbol RequestFramesLabel (Option SteinerForestRequestFramesSymbol))
    (code : requestFramesProgram part.again = part.code) (plain : part.delimiter = none) (reset : part.initial = none)
    (word : List SteinerForestRequestFramesSymbol) (before after : RequestFramesWords)
    (source : requestFramesTapes before part.source = word)
    (arranged : part.afterTapes word [] (requestFramesTapes before) = requestFramesTapes after) :
    RequestFramesRun (requestFramesCfg (some part.again) before) (requestFramesCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := requestFramesProgram) code word (requestFramesTapes before) source plain
  rw [arranged,reset] at run
  exact run

private def requestFramesPack (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    let saved := requestFramesArchives h n request flags
    RequestFramesRun (requestFramesCfg (some .reverseFlags) saved)
      (requestFramesCfg none {output := steinerUnaryForestRequestFramesAnswer h n request flags})
      (2*saved.raw.length+saved.exit.length+saved.entry.length+saved.card.length+saved.rankTarget.length+saved.rankSource.length+7) := by
  let saved := requestFramesArchives h n request flags
  let Z := saved.raw
  let E := saved.exit
  let I := saved.entry
  let C := saved.card
  let T := saved.rankTarget
  let S := saved.rankSource
  let D := forestRequestBoundary
  let withScratch := {saved with raw := [],scratch := Z.reverse}
  let packedFlags := {withScratch with scratch := [],output := D::Z}
  let packedExit := {packedFlags with exit := [],output := D::(E.reverse++D::Z)}
  let packedEntry := {packedExit with entry := [],output := D::(I.reverse++D::(E.reverse++D::Z))}
  let free := encodeSteinerUnaryForestRequestFreeFields h n request flags
  let packedCard := {packedEntry with card := [],output := D::free}
  let packedTarget := {packedCard with rankTarget := [],output := D::(T.reverse++D::free)}
  let final : RequestFramesWords := {output := steinerUnaryForestRequestFramesAnswer h n request flags}
  have reverseFlags := requestFramesMoveRun requestFramesReverseFlags rfl rfl rfl Z saved withScratch rfl (by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _)
  have packFlags := requestFramesMoveRun requestFramesPackFlags rfl rfl rfl Z.reverse withScratch packedFlags rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (List.cons D) ((List.append_nil _).trans (List.reverse_reverse Z)))
  have packExit := requestFramesMoveRun requestFramesPackExit rfl rfl rfl E packedFlags packedExit rfl (by
    funext port
    fin_cases port <;> rfl)
  have packEntry := requestFramesMoveRun requestFramesPackEntry rfl rfl rfl I packedExit packedEntry rfl (by
    funext port
    fin_cases port <;> rfl)
  have freeWord : free = C.reverse++D::(I.reverse++D::(E.reverse++D::Z)) := by
    simp only [free,C,I,E,Z,D,saved,requestFramesArchives,List.reverse_reverse,requestFramesFreeWord]
  have packCard := requestFramesMoveRun requestFramesPackCard rfl rfl rfl C packedEntry packedCard rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (List.cons D) freeWord.symm)
  have packTarget := requestFramesMoveRun requestFramesPackTarget rfl rfl rfl T packedCard packedTarget rfl (by
    funext port
    fin_cases port <;> rfl)
  have packSource := requestFramesMoveRun requestFramesPackSource rfl rfl rfl S packedTarget final rfl (by
    funext port
    fin_cases port <;> first | rfl | simp only [requestFramesPackSource,requestFramesMove,StackPrefixMove.afterTapes,
      List.nil_append,final,requestFramesTapes,
      packedTarget,steinerUnaryForestRequestFramesAnswer,S,T,D,saved,requestFramesArchives,List.reverse_reverse]; rfl)
  have run := requestFramesThen (requestFramesThen (requestFramesThen (requestFramesThen (requestFramesThen
    (requestFramesThen reverseFlags packFlags) packExit) packEntry) packCard) packTarget) packSource
  apply requestFramesWithin run
  simp only [List.length_reverse]
  change Z.length+1+(Z.length+1)+(E.length+1)+(I.length+1)+(C.length+1)+(T.length+1)+(S.length+1) ≤
    2*Z.length+E.length+I.length+C.length+T.length+S.length+7
  omega

/-- The original request word counts the four unary fields and the stored verdicts. -/
theorem encodeSteinerUnaryForestRequestFrames_length (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    (encodeSteinerUnaryForestRequestFrames h n request flags).length = h+n+request.1.val+request.2.val+flags.length+4 := by
  simp only [encodeSteinerUnaryForestRequestFrames,List.length_append,List.length_cons,List.length_map,List.length_replicate]
  omega

private theorem requestFramesCardLength (h n : ℕ) :
    (encodeSteinerUnaryForestCardinality h n).length = h+n+1 := by
  have word := congrArg List.length (requestFramesCardWord h n)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate] at word
  omega

private theorem requestFramesAttachmentLength (h n : ℕ) (side : Bool) (terminal : Fin n) :
    (encodeSteinerUnaryForestAttachmentColumn ⟨n,h,side,terminal⟩).length = 2*h+n+terminal.val+5 := by
  have word := congrArg List.length (requestFramesAttachmentWord h n side terminal)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate,List.length_nil] at word
  omega

/-- The shared original word expands by at most a constant factor. -/
theorem steinerUnaryForestRequestFramesAnswer_length_le (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    (steinerUnaryForestRequestFramesAnswer h n request flags).length ≤
      7*(encodeSteinerUnaryForestRequestFrames h n request flags).length := by
  simp only [steinerUnaryForestRequestFramesAnswer,requestFramesFreeWord,List.length_append,List.length_cons,List.length_map,
    encodeSteinerUnaryForestRequestFrames_length,encodeSteinerUnaryForestTerminalRank_length,
    requestFramesCardLength,requestFramesAttachmentLength]
  omega

/-- Frame both terminal computations and the complete free-row input in linear native time. -/
def steinerUnaryForestRequestFramesMachine_run (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    let raw := encodeSteinerUnaryForestRequestFrames h n request flags
    TM2OutputsInTime steinerUnaryForestRequestFramesMachine raw (some (steinerUnaryForestRequestFramesAnswer h n request flags))
      (9*raw.length) := by
  let raw := encodeSteinerUnaryForestRequestFrames h n request flags
  let answer := steinerUnaryForestRequestFramesAnswer h n request flags
  have first := requestFramesPrepare h n request flags
  have pack := requestFramesPack h n request flags
  have run := requestFramesThen first pack
  have source : initList steinerUnaryForestRequestFramesMachine raw = requestFramesCfg (some .start) {raw := raw} := by
    apply requestFramesCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have target : haltList steinerUnaryForestRequestFramesMachine answer = requestFramesCfg none {output := answer} := by
    apply requestFramesCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  rw [← source,← target] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [requestFramesArchives,List.length_reverse,List.length_map,encodeSteinerUnaryForestRequestFrames_length,
    encodeSteinerUnaryForestTerminalRank_length,requestFramesCardLength,requestFramesAttachmentLength]
  omega

/-- The same linear framing polynomial works for all dimensions and terminal labels. -/
noncomputable def steinerUnaryForestRequestFramesMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, ℕ × (Fin n × Fin n) × List Bool => encodeSteinerUnaryForestRequestFrames input.2.1 input.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestRequestFramesAnswer input.2.1 input.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestRequestFramesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 9*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryForestRequestFramesMachine_run input.2.1 input.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
