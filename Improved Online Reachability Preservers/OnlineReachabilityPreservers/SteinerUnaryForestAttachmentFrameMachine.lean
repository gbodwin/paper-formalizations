import OnlineReachabilityPreservers.SteinerUnaryForestAttachmentMachine

/-! Frame a terminal tag and copied leaf from one request and two decoded vertex records. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev AttachmentFrameSymbol := SteinerForestArcHeaderSymbol
private def attachmentFrameBoundary : AttachmentFrameSymbol := Sum.inl ()
private def attachmentFrameEnd : AttachmentFrameSymbol := Sum.inr none
private def attachmentFrameTally : AttachmentFrameSymbol := Sum.inr (some true)
private def attachmentFrameSide (outward : Bool) : AttachmentFrameSymbol := Sum.inr (some outward)
private def attachmentFrameUnary (value : ℕ) : List AttachmentFrameSymbol := List.replicate value attachmentFrameTally

/-- Supply the side, height and terminal once, followed by the ordered decoded pair. -/
def encodeSteinerUnaryForestAttachmentFrame (input : SteinerForestAttachmentInput) : List SteinerForestArcHeaderSymbol :=
  attachmentFrameSide input.outward ::
    (attachmentFrameUnary input.height++attachmentFrameEnd::
      (attachmentFrameUnary input.terminal++attachmentFrameEnd::
        encodeSteinerUnaryForestArcHeader (input.left,input.right)))

private inductive AttachmentFrameLabel where
  | direction | height (outward : Bool) | terminal (outward : Bool)
  | left (outward : Bool) | right (outward : Bool)
  | leafWord (outward : Bool) | leafHeader (outward : Bool)
  | tagWord (outward : Bool) | tagHeader
  deriving Fintype

private abbrev AttachmentFrameRegister := Option AttachmentFrameSymbol
private abbrev AttachmentFrameTapes := Fin 6 → List AttachmentFrameSymbol
private abbrev AttachmentFrameCode :=
  StackMachineTag.Program (Fin 6) AttachmentFrameSymbol AttachmentFrameLabel AttachmentFrameRegister

private def attachmentFrameGoto (state : AttachmentFrameLabel) : AttachmentFrameCode :=
  load (fun _ => none) (goto fun _ => state)
private def attachmentFrameRead (code : AttachmentFrameCode) : AttachmentFrameCode :=
  pop 0 (fun _ => id) code

private def attachmentFrameStartSide (outward : Bool) : AttachmentFrameCode :=
  push 1 (fun _ => attachmentFrameSide outward) <|
    push 2 (fun _ => attachmentFrameSide outward) (attachmentFrameGoto (.height outward))

private inductive AttachmentFrameMove where
  | height (outward : Bool) | left (outward : Bool) | right (outward : Bool)
  | leafWord (outward : Bool) | leafHeader (outward : Bool) | tagWord (outward : Bool) | tagHeader

private def attachmentFrameSource : AttachmentFrameMove → Fin 6
  | .height _ | .left _ | .right _ => 0
  | .leafWord outward => if outward then 3 else 4
  | .tagWord outward => if outward then 4 else 3
  | .leafHeader _ => 1
  | .tagHeader => 2

private def attachmentFrameDest : AttachmentFrameMove → Fin 6
  | .height _ => 1
  | .left _ => 3
  | .right _ => 4
  | _ => 5

private def attachmentFrameDelimiter : AttachmentFrameMove → Option AttachmentFrameSymbol
  | .height _ => some attachmentFrameEnd
  | .left _ => some attachmentFrameBoundary
  | _ => none

private def attachmentFrameInsert : AttachmentFrameMove → List AttachmentFrameSymbol
  | .height _ => [attachmentFrameEnd]
  | .leafHeader _ => [attachmentFrameBoundary]
  | _ => []

private def attachmentFrameFrom : AttachmentFrameMove → AttachmentFrameLabel
  | .height outward => .height outward
  | .left outward => .left outward
  | .right outward => .right outward
  | .leafWord outward => .leafWord outward
  | .leafHeader outward => .leafHeader outward
  | .tagWord outward => .tagWord outward
  | .tagHeader => .tagHeader

private def attachmentFrameAfter : AttachmentFrameMove → Option AttachmentFrameLabel
  | .height outward => some (.terminal outward)
  | .left outward => some (.right outward)
  | .right outward => some (.leafWord outward)
  | .leafWord outward => some (.leafHeader outward)
  | .leafHeader outward => some (.tagWord outward)
  | .tagWord _ => some .tagHeader
  | .tagHeader => none

private def attachmentFrameMove (phase : AttachmentFrameMove) :
    StackPrefixMove (Fin 6) AttachmentFrameSymbol AttachmentFrameLabel AttachmentFrameRegister where
  source := attachmentFrameSource phase
  destination := attachmentFrameDest phase
  apart := by cases phase <;> decide +revert
  delimiter := attachmentFrameDelimiter phase
  insert := attachmentFrameInsert phase
  again := attachmentFrameFrom phase
  after := attachmentFrameAfter phase
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def attachmentFrameProgram : AttachmentFrameLabel → AttachmentFrameCode
  | .direction => attachmentFrameRead <| branch (fun seen => seen == some (attachmentFrameSide true))
      (attachmentFrameStartSide true) (attachmentFrameStartSide false)
  | .height outward => (attachmentFrameMove (.height outward)).code
  | .terminal outward => attachmentFrameRead <| branch (fun seen => seen == some attachmentFrameTally)
      (push 1 (fun _ => attachmentFrameTally) <| push 2 (fun _ => attachmentFrameTally)
        (attachmentFrameGoto (.terminal outward)))
      (push 1 (fun _ => attachmentFrameEnd) <| push 2 (fun _ => attachmentFrameEnd)
        (attachmentFrameGoto (.left outward)))
  | .left outward => (attachmentFrameMove (.left outward)).code
  | .right outward => (attachmentFrameMove (.right outward)).code
  | .leafWord outward => (attachmentFrameMove (.leafWord outward)).code
  | .leafHeader outward => (attachmentFrameMove (.leafHeader outward)).code
  | .tagWord outward => (attachmentFrameMove (.tagWord outward)).code
  | .tagHeader => (attachmentFrameMove .tagHeader).code

/-- Copy the request metadata and arrange the two intact records in tag and leaf order. -/
abbrev steinerUnaryForestAttachmentFrameMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 5
  Γ _ := AttachmentFrameSymbol
  Λ := AttachmentFrameLabel
  σ := AttachmentFrameRegister
  m := attachmentFrameProgram
  main := .direction
  initialState := none

private def attachmentFrameTapes (raw leafHeader tagHeader left right output : List AttachmentFrameSymbol) :
    AttachmentFrameTapes := ![raw,leafHeader,tagHeader,left,right,output]

private def attachmentFrameCfg (state : Option AttachmentFrameLabel)
    (raw leafHeader tagHeader left right output : List AttachmentFrameSymbol) : steinerUnaryForestAttachmentFrameMachine.Cfg :=
  ⟨state,none,attachmentFrameTapes raw leafHeader tagHeader left right output⟩

private abbrev AttachmentFrameRun (a b : steinerUnaryForestAttachmentFrameMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestAttachmentFrameMachine.step a (some b) clock

private def attachmentFrameOne {a b : steinerUnaryForestAttachmentFrameMachine.Cfg}
    (step : steinerUnaryForestAttachmentFrameMachine.step a = some b) : AttachmentFrameRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def attachmentFrameThen {a b c : steinerUnaryForestAttachmentFrameMachine.Cfg} {x y : ℕ}
    (first : AttachmentFrameRun a b x) (next : AttachmentFrameRun b c y) : AttachmentFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def attachmentFrameWithin {a b : steinerUnaryForestAttachmentFrameMachine.Cfg} {x y : ℕ}
    (run : AttachmentFrameRun a b x) (fits : x ≤ y) : AttachmentFrameRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem attachmentFrameCfg_ext {a b : steinerUnaryForestAttachmentFrameMachine.Cfg}
    (state : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem attachmentFrameMoveCode (phase : AttachmentFrameMove) :
    attachmentFrameProgram (attachmentFrameMove phase).again = (attachmentFrameMove phase).code := by
  cases phase <;> rfl

private def attachmentFrameTransfer (phase : AttachmentFrameMove) (word boundary : List AttachmentFrameSymbol)
    (first last : AttachmentFrameTapes)
    (input : first (attachmentFrameSource phase) = word++boundary)
    (allowed : ∀ symbol ∈ word, (attachmentFrameMove phase).accept (some symbol) = true)
    (stop : (attachmentFrameMove phase).accept boundary.head? = false)
    (tapes : (attachmentFrameMove phase).afterTapes word boundary first = last) :
    AttachmentFrameRun ⟨some (attachmentFrameFrom phase),none,first⟩ ⟨attachmentFrameAfter phase,none,last⟩ (word.length+1) := by
  have moved := (attachmentFrameMove phase).run (attachmentFrameMoveCode phase) word boundary first input allowed stop
  rw [tapes] at moved
  exact moved

private def attachmentFrameTransferAll (phase : AttachmentFrameMove) (word : List AttachmentFrameSymbol)
    (first last : AttachmentFrameTapes)
    (input : first (attachmentFrameSource phase) = word) (delimiter : (attachmentFrameMove phase).delimiter = none)
    (tapes : (attachmentFrameMove phase).afterTapes word [] first = last) :
    AttachmentFrameRun ⟨some (attachmentFrameFrom phase),none,first⟩ ⟨attachmentFrameAfter phase,none,last⟩ (word.length+1) := by
  have moved := (attachmentFrameMove phase).runAll (attachmentFrameMoveCode phase) word first input delimiter
  rw [tapes] at moved
  exact moved

private theorem attachmentFrameDirectionStep (outward : Bool) (rest : List AttachmentFrameSymbol) :
    steinerUnaryForestAttachmentFrameMachine.step
      (attachmentFrameCfg (some .direction) (attachmentFrameSide outward::rest) [] [] [] [] []) =
      some (attachmentFrameCfg (some (.height outward)) rest [attachmentFrameSide outward] [attachmentFrameSide outward] [] [] []) := by
  cases outward <;> apply congrArg some <;> apply attachmentFrameCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private def attachmentFrameHeightRun (outward : Bool) (height : ℕ) (rest : List AttachmentFrameSymbol) :
    let heading := attachmentFrameSide outward
    let U := attachmentFrameUnary height
    AttachmentFrameRun (attachmentFrameCfg (some (.height outward)) (U++attachmentFrameEnd::rest) [heading] [heading] [] [] [])
      (attachmentFrameCfg (some (.terminal outward)) rest (attachmentFrameEnd::(U++[heading])) [heading] [] [] [])
      (height+1) := by
  let heading := attachmentFrameSide outward
  let U := attachmentFrameUnary height
  let before := attachmentFrameTapes (U++attachmentFrameEnd::rest) [heading] [heading] [] [] []
  let after := attachmentFrameTapes rest (attachmentFrameEnd::(U++[heading])) [heading] [] [] []
  let phase := AttachmentFrameMove.height outward
  have moved := (attachmentFrameMove phase).runUnary (attachmentFrameMoveCode phase) attachmentFrameTally height
    (attachmentFrameEnd::rest) before rfl rfl rfl
  have arranged : (attachmentFrameMove phase).afterTapes (List.replicate height attachmentFrameTally)
      (attachmentFrameEnd::rest) before = after := by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (fun left => attachmentFrameEnd::(left++[heading])) List.reverse_replicate
  rw [arranged] at moved
  exact moved

private theorem attachmentFrameTerminalTallyStep (outward : Bool) (raw leaf tag : List AttachmentFrameSymbol) :
    steinerUnaryForestAttachmentFrameMachine.step
      (attachmentFrameCfg (some (.terminal outward)) (attachmentFrameTally::raw) leaf tag [] [] []) =
      some (attachmentFrameCfg (some (.terminal outward)) raw (attachmentFrameTally::leaf) (attachmentFrameTally::tag) [] [] []) := by
  apply congrArg some
  apply attachmentFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem attachmentFrameTerminalEndStep (outward : Bool) (raw leaf tag : List AttachmentFrameSymbol) :
    steinerUnaryForestAttachmentFrameMachine.step
      (attachmentFrameCfg (some (.terminal outward)) (attachmentFrameEnd::raw) leaf tag [] [] []) =
      some (attachmentFrameCfg (some (.left outward)) raw (attachmentFrameEnd::leaf) (attachmentFrameEnd::tag) [] [] []) := by
  apply congrArg some
  apply attachmentFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem attachmentFrameUnaryAppend (count : ℕ) (rest : List AttachmentFrameSymbol) :
    attachmentFrameUnary count++attachmentFrameTally::rest = attachmentFrameUnary (count+1)++rest := by
  unfold attachmentFrameUnary
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

private def attachmentFrameTerminalRun (outward : Bool) (terminal : ℕ) (raw leaf tag : List AttachmentFrameSymbol) :
    let U := attachmentFrameUnary terminal
    AttachmentFrameRun (attachmentFrameCfg (some (.terminal outward)) (U++attachmentFrameEnd::raw) leaf tag [] [] [])
      (attachmentFrameCfg (some (.left outward)) raw (attachmentFrameEnd::(U++leaf)) (attachmentFrameEnd::(U++tag)) [] [] [])
      (terminal+1) := by
  induction terminal generalizing leaf tag with
  | zero => exact attachmentFrameOne (attachmentFrameTerminalEndStep outward raw leaf tag)
  | succ terminal ih =>
    have step := attachmentFrameOne (attachmentFrameTerminalTallyStep outward
      (attachmentFrameUnary terminal++attachmentFrameEnd::raw) leaf tag)
    have rest := ih (attachmentFrameTally::leaf) (attachmentFrameTally::tag)
    change AttachmentFrameRun _ (attachmentFrameCfg (some (.left outward)) raw
      (attachmentFrameEnd::(attachmentFrameUnary terminal++attachmentFrameTally::leaf))
      (attachmentFrameEnd::(attachmentFrameUnary terminal++attachmentFrameTally::tag)) [] [] []) _ at rest
    rw [attachmentFrameUnaryAppend,attachmentFrameUnaryAppend] at rest
    exact attachmentFrameWithin (attachmentFrameThen step rest) (by omega)

private def attachmentFrameLeafHeader (outward : Bool) (height terminal : ℕ) : List AttachmentFrameSymbol :=
  attachmentFrameSide outward::(attachmentFrameUnary height++attachmentFrameEnd::
    (attachmentFrameUnary terminal++[attachmentFrameEnd]))

private def attachmentFrameTagHeader (outward : Bool) (terminal : ℕ) : List AttachmentFrameSymbol :=
  attachmentFrameSide outward::(attachmentFrameUnary terminal++[attachmentFrameEnd])

private def attachmentFrameReadMeta (outward : Bool) (height terminal : ℕ) (raw : List AttachmentFrameSymbol) :
    let source := attachmentFrameLeafHeader outward height terminal++raw
    AttachmentFrameRun (attachmentFrameCfg (some .direction) source [] [] [] [] [])
      (attachmentFrameCfg (some (.left outward)) raw (attachmentFrameLeafHeader outward height terminal).reverse
        (attachmentFrameTagHeader outward terminal).reverse [] [] []) (height+terminal+3) := by
  let H := attachmentFrameUnary height
  let T := attachmentFrameUnary terminal
  let S := attachmentFrameSide outward
  let E := attachmentFrameEnd
  have direction := attachmentFrameOne (attachmentFrameDirectionStep outward (H++E::(T++E::raw)))
  have heightRead := attachmentFrameHeightRun outward height (T++E::raw)
  have terminalRead := attachmentFrameTerminalRun outward terminal raw (E::(H++[S])) [S]
  have hypothesis := attachmentFrameThen (attachmentFrameThen direction heightRead) terminalRead
  have leaf : E::(T++E::(H++[S])) = (attachmentFrameLeafHeader outward height terminal).reverse := by
    simp [attachmentFrameLeafHeader,H,T,S,E,attachmentFrameUnary,List.reverse_cons,List.reverse_append,List.append_assoc]
  have tag : E::(T++[S]) = (attachmentFrameTagHeader outward terminal).reverse := by
    simp [attachmentFrameTagHeader,T,S,E,attachmentFrameUnary,List.reverse_cons,List.reverse_append]
  have source : attachmentFrameLeafHeader outward height terminal++raw = S::(H++E::(T++E::raw)) := by
    simp only [attachmentFrameLeafHeader,H,T,S,E,List.cons_append,List.append_assoc,List.nil_append]
  change AttachmentFrameRun (attachmentFrameCfg (some .direction) (S::(H++E::(T++E::raw))) [] [] [] [] [])
    (attachmentFrameCfg (some (.left outward)) raw (E::(T++E::(H++[S]))) (E::(T++[S])) [] [] []) _ at hypothesis
  rw [leaf,tag,← source] at hypothesis
  exact attachmentFrameWithin hypothesis (by omega)

private def attachmentFrameVertexWord (fields : SteinerForestRankFields) : List AttachmentFrameSymbol :=
  (encodeSteinerUnaryForestVertexFields fields).map Sum.inr

private def attachmentFrameReadRecords (outward : Bool) (left right : SteinerForestRankFields)
    (leaf tag : List AttachmentFrameSymbol) :
    let L := attachmentFrameVertexWord left
    let R := attachmentFrameVertexWord right
    AttachmentFrameRun
      (attachmentFrameCfg (some (.left outward)) (L++attachmentFrameBoundary::R) leaf tag [] [] [])
      (attachmentFrameCfg (some (.leafWord outward)) [] leaf tag L.reverse R.reverse []) (L.length+R.length+2) := by
  let L := attachmentFrameVertexWord left
  let R := attachmentFrameVertexWord right
  let first := attachmentFrameTapes (L++attachmentFrameBoundary::R) leaf tag [] [] []
  let middle := attachmentFrameTapes R leaf tag L.reverse [] []
  let last := attachmentFrameTapes [] leaf tag L.reverse R.reverse []
  have allowed (symbol : AttachmentFrameSymbol) (present : symbol ∈ L) :
      (attachmentFrameMove (.left outward)).accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have readLeft := attachmentFrameTransfer (.left outward) L (attachmentFrameBoundary::R) first middle
    rfl allowed rfl (by funext i; fin_cases i <;> first | rfl | exact List.append_nil _)
  have readRight := attachmentFrameTransferAll (.right outward) R middle last rfl rfl
    (by funext i; fin_cases i <;> first | rfl | exact List.append_nil _)
  apply attachmentFrameWithin (attachmentFrameThen readLeft readRight)
  change L.length+1+(R.length+1) ≤ L.length+R.length+2
  omega

private def attachmentFramePacked (outward : Bool) (leaf tag left right : List AttachmentFrameSymbol) :
    List AttachmentFrameSymbol :=
  tag++(if outward then right else left)++attachmentFrameBoundary::
    (leaf++(if outward then left else right))

private def attachmentFrameEmit (outward : Bool) (leaf tag left right : List AttachmentFrameSymbol) :
    AttachmentFrameRun
      (attachmentFrameCfg (some (.leafWord outward)) [] leaf.reverse tag.reverse left.reverse right.reverse [])
      (attachmentFrameCfg none [] [] [] [] [] (attachmentFramePacked outward leaf tag left right))
      (leaf.length+tag.length+left.length+right.length+4) := by
  let leafData := if outward then left else right
  let tagData := if outward then right else left
  let leftKept := if outward then [] else left.reverse
  let rightKept := if outward then right.reverse else []
  let suffix := attachmentFrameBoundary::(leaf++leafData)
  let before := attachmentFrameTapes [] leaf.reverse tag.reverse left.reverse right.reverse []
  let copied := attachmentFrameTapes [] leaf.reverse tag.reverse leftKept rightKept leafData
  let withHeader := attachmentFrameTapes [] [] tag.reverse leftKept rightKept suffix
  let withTag := attachmentFrameTapes [] [] tag.reverse [] [] (tagData++suffix)
  let done := attachmentFrameTapes [] [] [] [] [] (attachmentFramePacked outward leaf tag left right)
  have leafWord := attachmentFrameTransferAll (.leafWord outward) leafData.reverse before copied
    (by cases outward <;> rfl) rfl (by
      cases outward <;> funext i <;> fin_cases i <;> first
      | rfl
      | exact (List.append_nil _).trans (List.reverse_reverse _))
  have leafHead := attachmentFrameTransferAll (.leafHeader outward) leaf.reverse copied withHeader rfl rfl (by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (fun word => attachmentFrameBoundary::(word++leafData)) (List.reverse_reverse _))
  have tagWord := attachmentFrameTransferAll (.tagWord outward) tagData.reverse withHeader withTag
    (by cases outward <;> rfl) rfl (by
      cases outward <;> funext i <;> fin_cases i <;> first
      | rfl
      | exact congrArg (·++suffix) (List.reverse_reverse _))
  have tagHead := attachmentFrameTransferAll .tagHeader tag.reverse withTag done rfl rfl (by
    funext i
    fin_cases i <;> first
    | rfl
    | change tag.reverse.reverse++(tagData++suffix) = attachmentFramePacked outward leaf tag left right
      simp only [attachmentFramePacked,tagData,leafData,suffix,List.reverse_reverse,List.append_assoc])
  rw [List.length_reverse] at leafWord leafHead tagWord tagHead
  have all := attachmentFrameThen (attachmentFrameThen (attachmentFrameThen leafWord leafHead) tagWord) tagHead
  refine attachmentFrameWithin all ?_
  cases outward <;> simp [leafData,tagData] <;> omega

private theorem attachmentFrameTagWord_encode (outward : Bool) (terminal : ℕ) (fields : SteinerForestRankFields) :
    (encodeSteinerUnaryForestTerminalTag ⟨outward,terminal,fields⟩).map Sum.inr =
      attachmentFrameTagHeader outward terminal++attachmentFrameVertexWord fields := by
  change (some outward::(List.replicate terminal (some true)++none::encodeSteinerUnaryForestVertexFields fields)).map
    Sum.inr = _
  simp only [attachmentFrameTagHeader,attachmentFrameSide,attachmentFrameEnd,attachmentFrameUnary,attachmentFrameTally,
    attachmentFrameVertexWord,List.map_cons,List.map_append,List.map_replicate,List.cons_append,List.append_assoc,
    List.nil_append]

private theorem attachmentFrameLeafWord_encode (outward : Bool) (height terminal : ℕ) (fields : SteinerForestRankFields) :
    (encodeSteinerUnaryForestLeaf ⟨outward,height,terminal,fields⟩).map Sum.inr =
      attachmentFrameLeafHeader outward height terminal++attachmentFrameVertexWord fields := by
  change (some outward::(List.replicate height (some true)++none::
    (List.replicate terminal (some true)++none::encodeSteinerUnaryForestVertexFields fields))).map Sum.inr = _
  simp only [attachmentFrameLeafHeader,attachmentFrameSide,attachmentFrameEnd,attachmentFrameUnary,attachmentFrameTally,
    attachmentFrameVertexWord,List.map_cons,List.map_append,List.map_replicate,List.cons_append,List.append_assoc,
    List.nil_append]

private theorem attachmentFramePacked_encode (input : SteinerForestAttachmentInput) :
    attachmentFramePacked input.outward (attachmentFrameLeafHeader input.outward input.height input.terminal)
      (attachmentFrameTagHeader input.outward input.terminal) (attachmentFrameVertexWord input.left)
      (attachmentFrameVertexWord input.right) = encodeSteinerUnaryForestAttachment input := by
  unfold encodeSteinerUnaryForestAttachment steinerForestAttachmentTagInput steinerForestAttachmentLeafInput
  rw [attachmentFrameTagWord_encode,attachmentFrameLeafWord_encode]
  cases input.outward <;> rfl

private theorem attachmentFrameLeafHeader_length (outward : Bool) (height terminal : ℕ) :
    (attachmentFrameLeafHeader outward height terminal).length = height+terminal+3 := by
  simp only [attachmentFrameLeafHeader,attachmentFrameUnary,List.length_append,List.length_cons,List.length_replicate,
    List.length_nil,Nat.zero_add]
  omega

private theorem attachmentFrameTagHeader_length (outward : Bool) (terminal : ℕ) :
    (attachmentFrameTagHeader outward terminal).length = terminal+2 := by
  simp only [attachmentFrameTagHeader,attachmentFrameUnary,List.length_append,List.length_cons,List.length_replicate,
    List.length_nil,Nat.zero_add]

private theorem attachmentFrameInputLength (input : SteinerForestAttachmentInput) :
    (encodeSteinerUnaryForestAttachmentFrame input).length =
      input.height+input.terminal+(attachmentFrameVertexWord input.left).length+
        (attachmentFrameVertexWord input.right).length+4 := by
  change (attachmentFrameSide input.outward::(attachmentFrameUnary input.height++attachmentFrameEnd::
    (attachmentFrameUnary input.terminal++attachmentFrameEnd::
      (attachmentFrameVertexWord input.left++attachmentFrameBoundary::attachmentFrameVertexWord input.right)))).length = _
  simp only [attachmentFrameUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The only extra symbols are the duplicated terminal field and its side and delimiter. -/
theorem encodeSteinerUnaryForestAttachment_length_eq (input : SteinerForestAttachmentInput) :
    (encodeSteinerUnaryForestAttachment input).length =
      (encodeSteinerUnaryForestAttachmentFrame input).length+input.terminal+2 := by
  rw [← attachmentFramePacked_encode,attachmentFrameInputLength]
  cases input.outward <;>
    simp only [attachmentFramePacked,Bool.false_eq_true,ite_true,ite_false,List.length_append,List.length_cons,
      attachmentFrameLeafHeader_length,attachmentFrameTagHeader_length] <;> omega

/-- The prepared pair is within twice the original decoded request frame size. -/
theorem encodeSteinerUnaryForestAttachment_length_le (input : SteinerForestAttachmentInput) :
    (encodeSteinerUnaryForestAttachment input).length ≤ 2*(encodeSteinerUnaryForestAttachmentFrame input).length := by
  have size := attachmentFrameInputLength input
  rw [encodeSteinerUnaryForestAttachment_length_eq]
  omega

private theorem attachmentFrameInit (word : List AttachmentFrameSymbol) :
    initList steinerUnaryForestAttachmentFrameMachine word = attachmentFrameCfg (some .direction) word [] [] [] [] [] := by
  apply attachmentFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem attachmentFrameDone (word : List AttachmentFrameSymbol) :
    haltList steinerUnaryForestAttachmentFrameMachine word = attachmentFrameCfg none [] [] [] [] [] word := by
  apply attachmentFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

/-- A single native run builds the exact tag and leaf input without a supplied duplicate terminal field. -/
noncomputable def steinerUnaryForestAttachmentFrameMachine_run (input : SteinerForestAttachmentInput) :
    let word := encodeSteinerUnaryForestAttachmentFrame input
    TM2OutputsInTime steinerUnaryForestAttachmentFrameMachine word (some (encodeSteinerUnaryForestAttachment input))
      (3*word.length+2) := by
  let L := attachmentFrameVertexWord input.left
  let R := attachmentFrameVertexWord input.right
  let H := attachmentFrameLeafHeader input.outward input.height input.terminal
  let T := attachmentFrameTagHeader input.outward input.terminal
  let pair := L++attachmentFrameBoundary::R
  let word := encodeSteinerUnaryForestAttachmentFrame input
  let X := word.length
  have inputShape : H++pair = word := by
    simp only [H,pair,word,attachmentFrameLeafHeader,encodeSteinerUnaryForestAttachmentFrame,encodeSteinerUnaryForestArcHeader,
      L,R,attachmentFrameVertexWord,attachmentFrameBoundary,List.cons_append,List.append_assoc,List.nil_append]
    rfl
  have metadata := attachmentFrameReadMeta input.outward input.height input.terminal pair
  have records := attachmentFrameReadRecords input.outward input.left input.right H.reverse T.reverse
  have emit := attachmentFrameEmit input.outward H T L R
  have run := attachmentFrameThen (attachmentFrameThen metadata records) emit
  change AttachmentFrameRun (attachmentFrameCfg (some .direction) (H++pair) [] [] [] [] [])
    (attachmentFrameCfg none [] [] [] [] [] (attachmentFramePacked input.outward H T L R)) _ at run
  rw [inputShape] at run
  have output : attachmentFramePacked input.outward H T L R = encodeSteinerUnaryForestAttachment input :=
    attachmentFramePacked_encode input
  rw [output] at run
  have sourceSize : X = input.height+input.terminal+L.length+R.length+4 := attachmentFrameInputLength input
  have leafSize : H.length = input.height+input.terminal+3 := attachmentFrameLeafHeader_length _ _ _
  have tagSize : T.length = input.terminal+2 := attachmentFrameTagHeader_length _ _
  change AttachmentFrameRun (initList _ word) (haltList _ _) (3*X+2)
  rw [attachmentFrameInit,attachmentFrameDone]
  apply attachmentFrameWithin run
  change input.height+input.terminal+3+(L.length+R.length+2)+(H.length+T.length+L.length+R.length+4) ≤ 3*X+2
  omega

/-- The original copied-vertex pair framer has a uniform linear clock. -/
noncomputable def steinerUnaryForestAttachmentFrameMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestAttachmentFrame id encodeSteinerUnaryForestAttachment where
  tm := steinerUnaryForestAttachmentFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestAttachmentFrameMachine_run input


/-- The request metadata without any vertex records. -/
def encodeSteinerUnaryForestAttachmentRequest (outward : Bool) (height terminal : ℕ) :
    List SteinerForestArcHeaderSymbol :=
  attachmentFrameLeafHeader outward height terminal

/-- Appending the ordered decoded pair gives the exact input of the native attachment framer. -/
theorem encodeSteinerUnaryForestAttachmentFrame_eq (input : SteinerForestAttachmentInput) :
    encodeSteinerUnaryForestAttachmentFrame input =
      encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal++
        encodeSteinerUnaryForestArcHeader (input.left,input.right) := by
  simp only [encodeSteinerUnaryForestAttachmentFrame,encodeSteinerUnaryForestAttachmentRequest,attachmentFrameLeafHeader,
    List.cons_append,List.append_assoc,List.nil_append]

theorem encodeSteinerUnaryForestAttachmentRequest_length (outward : Bool) (height terminal : ℕ) :
    (encodeSteinerUnaryForestAttachmentRequest outward height terminal).length = height+terminal+3 :=
  attachmentFrameLeafHeader_length outward height terminal

/-- The outer record separator is absent from the request metadata. -/
theorem encodeSteinerUnaryForestAttachmentRequest_ne_boundary (outward : Bool) (height terminal : ℕ)
    {symbol : SteinerForestArcHeaderSymbol} (present : symbol ∈ encodeSteinerUnaryForestAttachmentRequest outward height terminal) :
    symbol ≠ Sum.inl () := by
  have header : encodeSteinerUnaryForestAttachmentRequest outward height terminal =
      (some outward::(List.replicate height (some true)++none::(List.replicate terminal (some true)++[none]))).map Sum.inr := by
    simp only [encodeSteinerUnaryForestAttachmentRequest,attachmentFrameLeafHeader,attachmentFrameUnary,
      attachmentFrameSide,attachmentFrameEnd,attachmentFrameTally,List.map_cons,List.map_append,List.map_replicate,List.map_nil]
  rw [header] at present
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
  simp

end OnlineReachabilityPreservers
