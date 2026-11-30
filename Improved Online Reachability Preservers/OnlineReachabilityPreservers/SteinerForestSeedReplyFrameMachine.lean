import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalSeedLegMachine

/-! Separate the native lookup's root draw from its remaining replies and distinguish the two exhaustion responses. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The original seed reader has two exhaustion responses and one successful reply format. -/
inductive SteinerForestSeedReply where
  | sampleShort
  | decodeShort (unread : List Bool)
  | words (root : List Bool) (prefixes : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)

inductive SteinerForestSeedReplyMarker where
  | sampleShort | decodeShort | words | rootEnd
  deriving DecidableEq, Inhabited

instance : Fintype SteinerForestSeedReplyMarker where
  elems := {.sampleShort,.decodeShort,.words,.rootEnd}
  complete marker := by cases marker <;> decide

abbrev SteinerForestSeedReplySymbol := SteinerForestSeedReplyMarker ⊕ SteinerForestSeedLegLookupSymbol

private abbrev ReplyFrameSymbol := SteinerForestSeedReplySymbol

private def replyFrameWire (a : SteinerSeedLowCellLookupSymbol) : ReplyFrameSymbol := Sum.inr (Sum.inr a)
private def replyFrameGraph (a : SteinerGraphSeedStartSymbol) : ReplyFrameSymbol := replyFrameWire (Sum.inr a)
private def replyFrameBit (bit : Bool) : ReplyFrameSymbol := replyFrameGraph (steinerGraphSeedWordSymbol (some bit))
private def replyFrameCellEnd : ReplyFrameSymbol := replyFrameGraph (steinerGraphSeedWordSymbol none)
private def replyFrameRowEnd : ReplyFrameSymbol := replyFrameWire (Sum.inl ())
private def replyFrameDecodeMark : ReplyFrameSymbol := replyFrameGraph (Sum.inl ())

private def replyFrameRest (words : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) : List ReplyFrameSymbol :=
  (encodeSteinerSeedLowCellLookupReplies words).map replyFrameWire++
    replyFrameGraph steinerGraphSeedEarlyDivider::suffix.map replyFrameGraph

/-- The original lookup output is tagged uniformly for the reply frame. -/
def encodeSteinerForestSeedReply : SteinerForestSeedReply → List SteinerForestSeedReplySymbol
  | .sampleShort => []
  | .decodeShort unread => replyFrameDecodeMark::unread.map replyFrameBit
  | .words root prefixes suffix => root.map replyFrameBit++replyFrameCellEnd::replyFrameRowEnd::replyFrameRest prefixes suffix

/-- The root word has its own boundary. The remaining encoded replies and suffix stay in their original order. -/
def steinerForestSeedReplyFrame : SteinerForestSeedReply → List SteinerForestSeedReplySymbol
  | .sampleShort => [Sum.inl .sampleShort]
  | .decodeShort unread => Sum.inl .decodeShort::encodeSteinerForestSeedReply (.decodeShort unread)
  | .words root prefixes suffix => Sum.inl .words::(root.map replyFrameBit++Sum.inl .rootEnd::replyFrameRest prefixes suffix)

private theorem replyFrameLookupCons (root : List Bool) (rest : List (List Bool)) :
    encodeSteinerSeedLowCellLookupReplies (root::rest) =
      encodeSteinerSeedLowCellLookupReplies [root]++encodeSteinerSeedLowCellLookupReplies rest := by
  simp only [encodeSteinerSeedLowCellLookupReplies,List.map_cons,encodeSteinerUnaryForestHistoryBitScanRows,
    List.flatMap_cons,List.flatMap_nil,List.map_nil,List.append_nil,List.map_append]

private theorem replyFrameLookupRoot (root : List Bool) :
    (encodeSteinerSeedLowCellLookupReplies [root]).map replyFrameWire =
      root.map replyFrameBit++[replyFrameCellEnd,replyFrameRowEnd] := by
  simp only [encodeSteinerSeedLowCellLookupReplies,List.map_cons,encodeSteinerUnaryForestHistoryBitScanRows,
    List.flatMap_cons,List.flatMap_nil,List.map_nil,List.append_nil,List.map_append,List.map_map]
  let retag : Unit ⊕ Option Bool → SteinerSeedLowCellLookupSymbol
    | Sum.inl marker => Sum.inl marker
    | Sum.inr word => Sum.inr (steinerGraphSeedWordSymbol word)
  change ((root.map some++[none]).map (Sum.inr : Option Bool → Unit ⊕ Option Bool)).map (replyFrameWire ∘ retag)++
    [replyFrameRowEnd] = _
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
  rfl

private theorem replyFrameEncode_words (root : List Bool) (prefixes : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    encodeSteinerForestSeedReply (.words root prefixes suffix) =
      (encodeSteinerSeedLowCellLookupReplies (root::prefixes)++Sum.inr steinerGraphSeedEarlyDivider::suffix.map Sum.inr).map replyFrameWire := by
  rw [replyFrameLookupCons]
  simp only [encodeSteinerForestSeedReply,replyFrameRest,List.map_append,List.map_cons,List.map_map,
    replyFrameLookupRoot,List.append_assoc,List.cons_append,List.nil_append]
  rfl

/-- A supplied tape shorter than the graph's sample budget gives the exact sampling-exhaustion input. -/
theorem encodeSteinerForestSeedReply_sampleShort_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (short : tape.length < steinerBitBudget graph.toFinset h) :
    encodeSteinerForestSeedReply .sampleShort =
      (steinerUnaryForestOriginalSeedLegAnswer h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩).map Sum.inr := by
  rw [steinerUnaryForestOriginalSeedLegAnswer_original,steinerUnaryGraphSeedLowCellLookupAnswer_short _ _ _ _ short]
  rfl

/-- Exhaustion inside a complete sample retains the unread tape in the original result. -/
theorem encodeSteinerForestSeedReply_decodeShort_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (failed : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = none) :
    encodeSteinerForestSeedReply (.decodeShort unread) =
      (steinerUnaryForestOriginalSeedLegAnswer h graph (List.ofFn seed++unread) ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩).map
        Sum.inr := by
  rw [steinerUnaryForestOriginalSeedLegAnswer_original,steinerUnaryGraphSeedLowCellLookupAnswer_prefix,failed]
  simp only [Option.map_none,Option.getD_none,List.map_map]
  change _ = ((Sum.inl () : SteinerGraphSeedStartSymbol)::unread.map (fun bit => steinerGraphSeedWordSymbol (some bit))).map
    (Sum.inr ∘ Sum.inr ∘ Sum.inr)
  simp only [encodeSteinerForestSeedReply,List.map_cons,List.map_map]
  rfl

/-- On a complete successful sample, the first reply is the root draw and all subsequent replies are the prefix draws. -/
theorem encodeSteinerForestSeedReply_words_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) {fields}
    (decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields) :
    let positions := steinerForestTierSeedPositions h graph.toFinset trial root tier side node
    let words := steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions
    ∃ suffix, encodeSteinerForestSeedReply (.words (words.headD []) words.tail suffix) =
      (steinerUnaryForestOriginalSeedLegAnswer h graph (List.ofFn seed++unread) ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩).map
        Sum.inr := by
  intro positions words
  rw [steinerUnaryForestOriginalSeedLegAnswer_original,steinerUnaryGraphSeedLowCellLookupAnswer_prefix,decoded,
    Option.map_some,Option.getD_some,steinerGraphSeedLowCellLookupFieldAnswer,List.map_map]
  have first : words.headD []::words.tail = words := by
    change (steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions).headD []::
      (steinerSeedLowCellLookupWords (fields.1.map steinerSeedValueWord) positions).tail = _
    simp only [words,positions,steinerForestTierSeedPositions,steinerSeedLowCellLookupWords,List.map_cons,List.headD_cons,List.tail_cons]
  have matchFrame (suffix : List SteinerGraphSeedStartSymbol) :
      encodeSteinerForestSeedReply (.words (words.headD []) words.tail suffix) =
        (steinerSeedLowCellLookupAnswer (fields.1.map steinerSeedValueWord) suffix positions).map (Sum.inr ∘ Sum.inr) := by
    rw [replyFrameEncode_words,first,steinerSeedLowCellLookupAnswer_replyPrefix]
    rfl
  exact ⟨_,matchFrame _⟩

/-- Every finite original tape yields one of the three valid input formats on canonical leg coordinates. -/
theorem encodeSteinerForestSeedReply_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    ∃ reply, encodeSteinerForestSeedReply reply =
      (steinerUnaryForestOriginalSeedLegAnswer h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩).map Sum.inr := by
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · exact ⟨_,encodeSteinerForestSeedReply_sampleShort_original h graph tape trial root tier side node short⟩
  · let size := steinerBitBudget graph.toFinset h
    let saved := tape.take size
    have fits : size ≤ tape.length := Nat.le_of_not_gt short
    have length : saved.length = size := by simp [saved,Nat.min_eq_left fits]
    let seed (i : Fin size) := saved.get (Fin.cast length.symm i)
    have word : List.ofFn seed = saved := by
      apply List.ext_getElem
      · simp [length]
      · intro i _ _
        simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
    have splitTape : tape = List.ofFn seed++tape.drop size := by rw [word,List.take_append_drop]
    rw [splitTape]
    cases result : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
    | none => exact ⟨_,encodeSteinerForestSeedReply_decodeShort_original h graph seed (tape.drop size) trial root tier side node result⟩
    | some fields =>
      obtain ⟨suffix,formed⟩ := encodeSteinerForestSeedReply_words_original h graph seed (tape.drop size) trial root tier side node result
      exact ⟨_,formed⟩

private inductive ReplyFrameLabel where
  | inspect | saveRoot | separateRoot | restoreRoot
  deriving DecidableEq

private instance : Fintype ReplyFrameLabel where
  elems := {.inspect,.saveRoot,.separateRoot,.restoreRoot}
  complete label := by cases label <;> decide

private abbrev ReplyFrameRegister := Option ReplyFrameSymbol
private abbrev ReplyFrameCode := StackMachineTag.Program (Fin 2) ReplyFrameSymbol ReplyFrameLabel ReplyFrameRegister

private def replyFrameSavePart : StackPrefixMove (Fin 2) ReplyFrameSymbol ReplyFrameLabel ReplyFrameRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some replyFrameCellEnd
  insert := []
  again := .saveRoot
  after := some .separateRoot
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def replyFrameRestorePart : StackPrefixMove (Fin 2) ReplyFrameSymbol ReplyFrameLabel ReplyFrameRegister where
  source := 1
  destination := 0
  apart := by decide
  delimiter := none
  insert := [Sum.inl .words]
  again := .restoreRoot
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def replyFrameProgram : ReplyFrameLabel → ReplyFrameCode
  | .inspect => pop 0 (fun _ => id) <|
      branch Option.isSome
        (push 0 (fun seen => seen.getD replyFrameDecodeMark) <|
          branch (fun seen => decide (seen = some replyFrameDecodeMark))
            (push 0 (fun _ => Sum.inl .decodeShort) (load (fun _ => none) halt))
            (load (fun _ => none) (goto fun _ => .saveRoot)))
        (push 0 (fun _ => Sum.inl .sampleShort) (load (fun _ => none) halt))
  | .saveRoot => replyFrameSavePart.code
  | .separateRoot => pop 0 (fun _ => id) <| push 0 (fun _ => Sum.inl .rootEnd) <|
      load (fun _ => none) (goto fun _ => .restoreRoot)
  | .restoreRoot => replyFrameRestorePart.code

/-- Reframe the root cell in place and keep the remaining reply and unread fields. -/
abbrev steinerForestSeedReplyFrameMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := ReplyFrameSymbol
  Λ := ReplyFrameLabel
  σ := ReplyFrameRegister
  m := replyFrameProgram
  main := .inspect
  initialState := none

private def replyFrameTapes (live scratch : List ReplyFrameSymbol) : Fin 2 → List ReplyFrameSymbol := ![live,scratch]

private def replyFrameCfg (label : Option ReplyFrameLabel) (live scratch : List ReplyFrameSymbol) :
    steinerForestSeedReplyFrameMachine.Cfg := ⟨label,none,replyFrameTapes live scratch⟩

private abbrev ReplyFrameRun (a b : steinerForestSeedReplyFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerForestSeedReplyFrameMachine.step a (some b) time

private def replyFrameThen {a b c : steinerForestSeedReplyFrameMachine.Cfg} {x y : ℕ}
    (first : ReplyFrameRun a b x) (last : ReplyFrameRun b c y) : ReplyFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem replyFrameUpdateLive (live scratch word : List ReplyFrameSymbol) :
    Function.update (replyFrameTapes live scratch) 0 word = replyFrameTapes word scratch := by
  funext slot; fin_cases slot <;> rfl

private theorem replyFrameUpdateScratch (live scratch word : List ReplyFrameSymbol) :
    Function.update (replyFrameTapes live scratch) 1 word = replyFrameTapes live word := by
  funext slot; fin_cases slot <;> rfl

private def replyFrameInspectKeep (first : ReplyFrameSymbol) (rest : List ReplyFrameSymbol)
    (different : first ≠ replyFrameDecodeMark) :
    ReplyFrameRun (replyFrameCfg (some .inspect) (first::rest) []) (replyFrameCfg (some .saveRoot) (first::rest) []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have read : replyFrameTapes (first::rest) [] 0 = first::rest := rfl
  change some (TM2.stepAux (replyFrameProgram .inspect) none (replyFrameTapes (first::rest) [])) = _
  simp only [replyFrameProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,
    Function.update_self,Option.getD_some,Option.some.injEq,different,decide_false,Bool.cond_false,replyFrameUpdateLive]
  rfl

private def replyFrameInspectShort :
    ReplyFrameRun (replyFrameCfg (some .inspect) [] [])
      (replyFrameCfg none (steinerForestSeedReplyFrame .sampleShort) []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have read : replyFrameTapes [] [] 0 = [] := rfl
  change some (TM2.stepAux (replyFrameProgram .inspect) none (replyFrameTapes [] [])) = _
  simp only [replyFrameProgram,TM2.stepAux,read,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,
    Function.update_self,replyFrameUpdateLive]
  rfl

private def replyFrameInspectReject (unread : List Bool) :
    ReplyFrameRun (replyFrameCfg (some .inspect) (encodeSteinerForestSeedReply (.decodeShort unread)) [])
      (replyFrameCfg none (steinerForestSeedReplyFrame (.decodeShort unread)) []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let raw := replyFrameDecodeMark::unread.map replyFrameBit
  have read : replyFrameTapes raw [] 0 = raw := rfl
  change some (TM2.stepAux (replyFrameProgram .inspect) none (replyFrameTapes raw [])) = _
  simp only [replyFrameProgram,TM2.stepAux,read,raw,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,
    Function.update_self,Option.getD_some,replyFrameUpdateLive]
  rfl

private def replyFrameSeparate (rest saved : List ReplyFrameSymbol) :
    ReplyFrameRun (replyFrameCfg (some .separateRoot) (replyFrameRowEnd::rest) saved)
      (replyFrameCfg (some .restoreRoot) (Sum.inl .rootEnd::rest) saved) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have read : replyFrameTapes (replyFrameRowEnd::rest) saved 0 = replyFrameRowEnd::rest := rfl
  change some (TM2.stepAux (replyFrameProgram .separateRoot) none (replyFrameTapes (replyFrameRowEnd::rest) saved)) = _
  simp only [replyFrameProgram,TM2.stepAux,read,List.tail_cons,Function.update_self,replyFrameUpdateLive]
  rfl

private def replyFrameRunWords (root : List Bool) (prefixes : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    ReplyFrameRun (replyFrameCfg (some .inspect) (encodeSteinerForestSeedReply (.words root prefixes suffix)) [])
      (replyFrameCfg none (steinerForestSeedReplyFrame (.words root prefixes suffix)) []) (2*root.length+4) := by
  let digits := root.map replyFrameBit
  let rest := replyFrameRest prefixes suffix
  let raw := digits++replyFrameCellEnd::replyFrameRowEnd::rest
  have start : ReplyFrameRun (replyFrameCfg (some .inspect) raw []) (replyFrameCfg (some .saveRoot) raw []) 1 := by
    cases root with
    | nil => exact replyFrameInspectKeep replyFrameCellEnd (replyFrameRowEnd::rest) (by decide)
    | cons first more =>
      exact replyFrameInspectKeep (replyFrameBit first)
        (more.map replyFrameBit++replyFrameCellEnd::replyFrameRowEnd::rest) (by cases first <;> decide)
  have allowed (symbol : ReplyFrameSymbol) (present : symbol ∈ digits) : replyFrameSavePart.accept (some symbol) = true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
    cases bit <;> decide
  have save := replyFrameSavePart.run (host := replyFrameProgram) rfl digits (replyFrameCellEnd::replyFrameRowEnd::rest)
    (replyFrameTapes raw []) rfl allowed rfl
  have saveTapes : replyFrameSavePart.afterTapes digits (replyFrameCellEnd::replyFrameRowEnd::rest) (replyFrameTapes raw []) =
      replyFrameTapes (replyFrameRowEnd::rest) digits.reverse := by
    change Function.update (Function.update (replyFrameTapes raw []) 1 ([]++digits.reverse++[])) 0 (replyFrameRowEnd::rest) = _
    simp only [List.nil_append,List.append_nil,replyFrameUpdateScratch,replyFrameUpdateLive]
  rw [saveTapes] at save
  have saved : ReplyFrameRun (replyFrameCfg (some .saveRoot) raw [])
      (replyFrameCfg (some .separateRoot) (replyFrameRowEnd::rest) digits.reverse) (digits.length+1) := save
  have separated := replyFrameSeparate rest digits.reverse
  have restore := replyFrameRestorePart.runAll (host := replyFrameProgram) rfl digits.reverse
    (replyFrameTapes (Sum.inl .rootEnd::rest) digits.reverse) rfl rfl
  have restoreTapes : replyFrameRestorePart.afterTapes digits.reverse [] (replyFrameTapes (Sum.inl .rootEnd::rest) digits.reverse) =
      replyFrameTapes (steinerForestSeedReplyFrame (.words root prefixes suffix)) [] := by
    change Function.update (Function.update (replyFrameTapes (Sum.inl .rootEnd::rest) digits.reverse) 0
      ([Sum.inl .words]++digits.reverse.reverse++Sum.inl .rootEnd::rest)) 1 [] = _
    simp only [List.reverse_reverse,List.singleton_append,replyFrameUpdateLive,replyFrameUpdateScratch]
    rfl
  rw [restoreTapes,List.length_reverse] at restore
  have restored : ReplyFrameRun (replyFrameCfg (some .restoreRoot) (Sum.inl .rootEnd::rest) digits.reverse)
      (replyFrameCfg none (steinerForestSeedReplyFrame (.words root prefixes suffix)) []) (digits.length+1) := restore
  have run := replyFrameThen (replyFrameThen (replyFrameThen start saved) separated) restored
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [digits,List.length_map]
  omega

private def replyFrameExec (reply : SteinerForestSeedReply) :
    ReplyFrameRun (replyFrameCfg (some .inspect) (encodeSteinerForestSeedReply reply) [])
      (replyFrameCfg none (steinerForestSeedReplyFrame reply) []) (2*(encodeSteinerForestSeedReply reply).length+4) := by
  cases reply with
  | sampleShort =>
    exact ⟨replyFrameInspectShort.toEvalsTo,replyFrameInspectShort.steps_le_m.trans (by decide)⟩
  | decodeShort unread =>
    let run := replyFrameInspectReject unread
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩
  | words root prefixes suffix =>
    let run := replyFrameRunWords root prefixes suffix
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [encodeSteinerForestSeedReply,List.length_append,List.length_cons,List.length_map]
    omega

/-- Separating the root from the other cells takes linear time. An exhaustion reply takes one transition. -/
noncomputable def steinerForestSeedReplyFrameClock : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C 4

/-- The native reply framer retains all fields after the root cell and leaves the scratch tape empty. -/
noncomputable def steinerForestSeedReplyFrameMachine_run (reply : SteinerForestSeedReply) :
    TM2OutputsInTime steinerForestSeedReplyFrameMachine (encodeSteinerForestSeedReply reply) (some (steinerForestSeedReplyFrame reply))
      (steinerForestSeedReplyFrameClock.eval (encodeSteinerForestSeedReply reply).length) := by
  let raw := encodeSteinerForestSeedReply reply
  let out := steinerForestSeedReplyFrame reply
  have init : replyFrameCfg (some .inspect) raw [] = initList steinerForestSeedReplyFrameMachine raw := by
    apply congrArg (TM2.Cfg.mk (some ReplyFrameLabel.inspect) none)
    funext slot; fin_cases slot <;> rfl
  have final : replyFrameCfg none out [] = haltList steinerForestSeedReplyFrameMachine out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  have run := replyFrameExec reply
  change ReplyFrameRun (replyFrameCfg (some .inspect) raw []) (replyFrameCfg none out []) _ at run
  rw [init,final] at run
  simp only [steinerForestSeedReplyFrameClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  exact run

/-- The three original reply formats have a common linear-time native encoder. -/
noncomputable def steinerForestSeedReplyFrameMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerForestSeedReply id steinerForestSeedReplyFrame where
  tm := steinerForestSeedReplyFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerForestSeedReplyFrameClock
  outputsFun reply := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerForestSeedReplyFrameMachine_run reply

/-- The framing adds at most one symbol to the original reply. -/
theorem steinerForestSeedReplyFrame_length_le (reply : SteinerForestSeedReply) :
    (steinerForestSeedReplyFrame reply).length ≤ (encodeSteinerForestSeedReply reply).length+1 := by
  cases reply <;> simp only [steinerForestSeedReplyFrame,encodeSteinerForestSeedReply,List.length_append,List.length_cons,
    List.length_nil,List.length_map] <;> omega

end OnlineReachabilityPreservers
