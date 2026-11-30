import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryHistoryRankScanMachine

/-! Turn consecutive prefix ranks into the ordered copied capacity addresses. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def copiedRankPair (offset : ℕ) (side : Bool) (parent child : ℕ) : ℕ × ℕ :=
  let address := steinerForestAncestorAddress offset side parent child
  (address.row,address.column)

private def copiedRankPairsFrom (offset : ℕ) (side : Bool) (previous : ℕ) (ranks : List ℕ) : List (ℕ × ℕ) :=
  List.zipWith (copiedRankPair offset side) (previous::ranks) ranks

/-- Consecutive relative ranks form the edge addresses of the leg in their traversal order. -/
def steinerForestCopiedRankPairs (offset : ℕ) (side : Bool) (ranks : List ℕ) : List (ℕ × ℕ) :=
  copiedRankPairsFrom offset side 0 ranks

/-- The root has rank zero, and every next parent rank is the preceding child rank. -/
theorem steinerForestCopiedRankPairs_original {n h : ℕ} (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side (steinerHistoryPrefixRanks n h (node.val.map Fin.val)) =
      (steinerForestAncestorAddresses root side node).map (fun address => (address.row,address.column)) := by
  let rank (depth : ℕ) := (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node depth)).val
  let ranks := steinerHistoryPrefixRanks n h (node.val.map Fin.val)
  let offset := steinerForestCopyRankOffset n h root.val side
  have child (depth : ℕ) (fits : depth < node.val.length) : ranks[depth]? = some (rank (depth+1)) := by
    rw [show ranks = (List.range node.val.length).map (fun depth => rank (depth+1)) from steinerHistoryPrefixRanks_exact node]
    simp only [List.getElem?_map,List.getElem?_range fits,Option.map_some]
  have parent (depth : ℕ) (fits : depth < node.val.length) : (0::ranks)[depth]? = some (rank depth) := by
    cases depth with
    | zero =>
      have empty : rank 0 = 0 := by cases h <;> rfl
      simp only [List.getElem?_cons_zero,empty]
    | succ depth =>
      rw [List.getElem?_cons_succ]
      exact child depth (by omega)
  apply List.ext_getElem?
  intro depth
  change (copiedRankPairsFrom offset side 0 ranks)[depth]? = _
  rw [copiedRankPairsFrom,List.getElem?_zipWith,List.getElem?_map]
  by_cases fits : depth < node.val.length
  · rw [child depth fits,parent depth fits,steinerForestAncestorAddresses_getElem? root side node depth fits]
    exact congrArg (fun address : SteinerForestAncestorAddress => some (address.row,address.column))
      (steinerForestAncestorAddress_prefix root side node depth fits)
  · have size : ranks.length = node.val.length := by
      simp only [ranks,steinerHistoryPrefixRanks_exact,List.length_map,List.length_range]
    have edges : (steinerForestAncestorAddresses root side node).length = node.val.length := steinerForestAncestorAddresses_length _ _ _
    have noRank : ranks[depth]? = none := List.getElem?_eq_none (by omega)
    have noAddress : (steinerForestAncestorAddresses root side node)[depth]? = none := List.getElem?_eq_none (by omega)
    rw [noRank,noAddress]
    cases (0::ranks)[depth]? <;> rfl

private abbrev CopiedPairSymbol := Unit ⊕ Option Bool
private def copiedPairTally : CopiedPairSymbol := Sum.inr (some true)
private def copiedPairTallyWord (n : ℕ) : List CopiedPairSymbol := List.replicate n copiedPairTally
private def copiedPairField : CopiedPairSymbol := Sum.inr none
private def copiedPairBoundary : CopiedPairSymbol := Sum.inl ()
private def copiedPairSide (side : Bool) : CopiedPairSymbol := Sum.inr (some side)

private def copiedPairRow (pair : ℕ × ℕ) : List CopiedPairSymbol :=
  copiedPairTallyWord pair.1++copiedPairField::(copiedPairTallyWord pair.2++[copiedPairField,copiedPairBoundary])

/-- The capacity reader uses two unary ranks and an outer boundary before the corresponding draw. -/
def encodeSteinerUnaryForestCopiedRankRows (pairs : List (ℕ × ℕ)) : List (Unit ⊕ Option Bool) :=
  pairs.flatMap copiedPairRow

/-- The copied block offset and direction are supplied before the native rank scan's output. -/
def encodeSteinerUnaryForestCopiedRankPairs (offset : ℕ) (side : Bool) (ranks : List ℕ) : List (Unit ⊕ Option Bool) :=
  copiedPairTallyWord offset++copiedPairBoundary::copiedPairSide side::encodeSteinerUnaryHistoryRankWords ranks

def steinerUnaryForestCopiedRankPairsAnswer (offset : ℕ) (side : Bool) (ranks : List ℕ) : List (Unit ⊕ Option Bool) :=
  encodeSteinerUnaryForestCopiedRankRows (steinerForestCopiedRankPairs offset side ranks)

private theorem copiedPairRanks_cons (rank : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryHistoryRankWords (rank::rest) =
      copiedPairTallyWord rank++copiedPairBoundary::encodeSteinerUnaryHistoryRankWords rest := by
  simp only [encodeSteinerUnaryHistoryRankWords,List.flatMap_cons,List.append_assoc,List.singleton_append]
  rfl

private theorem copiedPairRanks_nil : encodeSteinerUnaryHistoryRankWords [] = [] := rfl

private inductive CopiedPairMove where
  | saveOffset | collect (side : Bool) | prevRow | prevColumn | advance (side : Bool) | emit
  deriving Fintype

private inductive CopiedPairCopy where
  | start | offset | child
  deriving DecidableEq

private instance : Fintype CopiedPairCopy where
  elems := {.start,.offset,.child}
  complete phase := by cases phase <;> decide

private inductive CopiedPairLabel where
  | move (phase : CopiedPairMove) | readSide | inspect (side : Bool)
  | copy (phase : CopiedPairCopy) (side : Bool) | restore (phase : CopiedPairCopy) (side : Bool)
  | markRow | markColumn | clearOffset | clearPrevious
  deriving Fintype

private abbrev CopiedPairRegister := Option CopiedPairSymbol
private abbrev CopiedPairCode := StackMachineTag.Program (Fin 6) CopiedPairSymbol CopiedPairLabel CopiedPairRegister

private def copiedPairTransfer (source destination : Fin 6) (apart : source ≠ destination) (delimiter : Option CopiedPairSymbol)
    (insert : List CopiedPairSymbol) (phase : CopiedPairMove) (after : Option CopiedPairLabel) :
    StackPrefixMove (Fin 6) CopiedPairSymbol CopiedPairLabel CopiedPairRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def copiedPairMove : CopiedPairMove → StackPrefixMove (Fin 6) CopiedPairSymbol CopiedPairLabel CopiedPairRegister
  | .saveOffset => copiedPairTransfer 0 1 (by decide) (some copiedPairBoundary) [] .saveOffset (some .readSide)
  | .collect side => copiedPairTransfer 0 2 (by decide) (some copiedPairBoundary) [] (.collect side) (some (.copy .offset side))
  | .prevRow => copiedPairTransfer 3 4 (by decide) none [copiedPairField] .prevRow (some (.copy .child true))
  | .prevColumn => copiedPairTransfer 3 4 (by decide) none [copiedPairBoundary,copiedPairField] .prevColumn (some (.move (.advance false)))
  | .advance side => copiedPairTransfer 2 3 (by decide) none [] (.advance side) (some (.inspect side))
  | .emit => copiedPairTransfer 4 0 (by decide) none [] .emit none

private def copiedPairCopy (phase : CopiedPairCopy) (side : Bool) :
    StackWordCopy (Fin 6) CopiedPairSymbol CopiedPairLabel CopiedPairRegister where
  source := match phase with | .start | .offset => 1 | .child => 2
  scratch := 5
  destination := match phase with | .start => 3 | .offset => 2 | .child => 4
  source_scratch := by cases phase <;> decide
  source_destination := by cases phase <;> decide
  scratch_destination := by cases phase <;> decide
  scan := .copy phase side
  restore := .restore phase side
  after := some (match phase with
    | .start => .inspect side
    | .offset => if side then .move .prevRow else .copy .child false
    | .child => if side then .markColumn else .markRow)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def copiedPairNext (label : CopiedPairLabel) : CopiedPairCode := load (fun _ => none) (goto fun _ => label)

private def copiedPairClear (slot : Fin 6) (again after : CopiedPairLabel) : CopiedPairCode :=
  pop slot (fun _ => id) <| branch Option.isSome (copiedPairNext again) (copiedPairNext after)

private def copiedPairProgram : CopiedPairLabel → CopiedPairCode
  | .move phase => (copiedPairMove phase).code
  | .readSide => pop 0 (fun _ => id) <|
      branch (fun token => decide (token = some (copiedPairSide true))) (copiedPairNext (.copy .start true)) (copiedPairNext (.copy .start false))
  | .inspect side => pop 0 (fun _ => id) <|
      branch Option.isSome
        (push 0 (fun token => token.getD copiedPairBoundary) (copiedPairNext (.move (.collect side))))
        (copiedPairNext .clearOffset)
  | .copy phase side => (copiedPairCopy phase side).scanCode
  | .restore phase side => (copiedPairCopy phase side).restorePart.code
  | .markRow => push 4 (fun _ => copiedPairField) (copiedPairNext (.move .prevColumn))
  | .markColumn => push 4 (fun _ => copiedPairField) <| push 4 (fun _ => copiedPairBoundary)
      (copiedPairNext (.move (.advance true)))
  | .clearOffset => copiedPairClear 1 .clearOffset .clearPrevious
  | .clearPrevious => copiedPairClear 3 .clearPrevious (.move .emit)

/-- Keep the previous absolute rank and emit the next directed pair in one scan of the rank records. -/
abbrev steinerUnaryForestCopiedRankPairsMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := CopiedPairSymbol
  Λ := CopiedPairLabel
  σ := CopiedPairRegister
  m := copiedPairProgram
  main := .move .saveOffset
  initialState := none

private structure CopiedPairBuffers where
  live : List CopiedPairSymbol := []
  offset : List CopiedPairSymbol := []
  child : List CopiedPairSymbol := []
  previous : List CopiedPairSymbol := []
  output : List CopiedPairSymbol := []
  scratch : List CopiedPairSymbol := []

private def copiedPairTapes (b : CopiedPairBuffers) : Fin 6 → List CopiedPairSymbol :=
  ![b.live,b.offset,b.child,b.previous,b.output,b.scratch]

private def copiedPairCfg (label : Option CopiedPairLabel) (buffers : CopiedPairBuffers) :
    steinerUnaryForestCopiedRankPairsMachine.Cfg := ⟨label,none,copiedPairTapes buffers⟩

private abbrev CopiedPairRun (a b : steinerUnaryForestCopiedRankPairsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestCopiedRankPairsMachine.step a (some b) time

private def copiedPairThen {a b c : steinerUnaryForestCopiedRankPairsMachine.Cfg} {x y : ℕ}
    (first : CopiedPairRun a b x) (last : CopiedPairRun b c y) :
    CopiedPairRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem copiedPairUpdateLive (b : CopiedPairBuffers) (word : List CopiedPairSymbol) :
    Function.update (copiedPairTapes b) 0 word = copiedPairTapes {b with live := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem copiedPairUpdateOutput (b : CopiedPairBuffers) (word : List CopiedPairSymbol) :
    Function.update (copiedPairTapes b) 4 word = copiedPairTapes {b with output := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem copiedPairTallies_reverse (n : ℕ) : (copiedPairTallyWord n).reverse = copiedPairTallyWord n := by
  simp only [copiedPairTallyWord,List.reverse_replicate]

private theorem copiedPairTallies_add (a b : ℕ) : copiedPairTallyWord a++copiedPairTallyWord b = copiedPairTallyWord (a+b) :=
  (List.replicate_add _ _ _).symm

private def copiedPairMoveAll (phase : CopiedPairMove) (word : List CopiedPairSymbol) (before after : CopiedPairBuffers)
    (delimiter : (copiedPairMove phase).delimiter = none) (input : copiedPairTapes before (copiedPairMove phase).source = word)
    (tapes : (copiedPairMove phase).afterTapes word [] (copiedPairTapes before) = copiedPairTapes after)
    (label : (copiedPairMove phase).again = .move phase) (init : (copiedPairMove phase).initial = none) :
    CopiedPairRun (copiedPairCfg (some (.move phase)) before) (copiedPairCfg (copiedPairMove phase).after after) (word.length+1) := by
  let part := copiedPairMove phase
  have start : copiedPairProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have run := part.runAll (host := copiedPairProgram) start word (copiedPairTapes before) input delimiter
  rw [show part.afterTapes word [] (copiedPairTapes before) = _ from tapes,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def copiedPairSaveCount (phase : CopiedPairMove) (count : ℕ) (tail : List CopiedPairSymbol) (before after : CopiedPairBuffers)
    (delimiter : (copiedPairMove phase).delimiter = some copiedPairBoundary)
    (input : copiedPairTapes before (copiedPairMove phase).source = copiedPairTallyWord count++copiedPairBoundary::tail)
    (tapes : (copiedPairMove phase).afterTapes (copiedPairTallyWord count) (copiedPairBoundary::tail) (copiedPairTapes before) = copiedPairTapes after)
    (label : (copiedPairMove phase).again = .move phase) (init : (copiedPairMove phase).initial = none) :
    CopiedPairRun (copiedPairCfg (some (.move phase)) before) (copiedPairCfg (copiedPairMove phase).after after) (count+1) := by
  let part := copiedPairMove phase
  have start : copiedPairProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have accept (symbol : CopiedPairSymbol) (member : symbol ∈ copiedPairTallyWord count) : part.accept (some symbol) = true := by
    rw [show symbol = copiedPairTally from List.eq_of_mem_replicate member]
    have distinct : copiedPairTally ≠ copiedPairBoundary := by decide
    simp [part,StackPrefixMove.accept,delimiter,distinct]
  have stop : part.accept (copiedPairBoundary::tail).head? = false := by
    simp [part,StackPrefixMove.accept,delimiter]
  have run := part.run (host := copiedPairProgram) start (copiedPairTallyWord count) (copiedPairBoundary::tail)
    (copiedPairTapes before) input accept stop
  rw [show part.afterTapes _ _ _ = _ from tapes,show part.again = _ from label,show part.initial = _ from init,
    show (copiedPairTallyWord count).length = count from List.length_replicate] at run
  exact run

private def copiedPairCopyCount (phase : CopiedPairCopy) (side : Bool) (n : ℕ) (before after : CopiedPairBuffers)
    (source : copiedPairTapes before (copiedPairCopy phase side).source = copiedPairTallyWord n)
    (scratch : before.scratch = [])
    (result : Function.update (copiedPairTapes before) (copiedPairCopy phase side).destination
      ((copiedPairTallyWord n).reverse++copiedPairTapes before (copiedPairCopy phase side).destination) = copiedPairTapes after) :
    CopiedPairRun (copiedPairCfg (some (.copy phase side)) before) (copiedPairCfg (copiedPairCopy phase side).after after) (2*n+2) := by
  have run := (copiedPairCopy phase side).run (host := copiedPairProgram) rfl rfl (copiedPairTallyWord n)
    (copiedPairTapes before) source scratch
  rw [result,show (copiedPairTallyWord n).length = n from List.length_replicate] at run
  exact run

private def copiedPairRead (side : Bool) (b : CopiedPairBuffers) :
    CopiedPairRun (copiedPairCfg (some .readSide) {b with live := copiedPairSide side::b.live})
      (copiedPairCfg (some (.copy .start side)) b) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let current := {b with live := copiedPairSide side::b.live}
  have input : copiedPairTapes current 0 = copiedPairSide side::b.live := rfl
  have after : Function.update (copiedPairTapes current) 0 b.live = copiedPairTapes b := by
    funext slot; fin_cases slot <;> rfl
  change some (TM2.stepAux (copiedPairProgram .readSide) none (copiedPairTapes current)) = _
  simp only [copiedPairProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,id_eq,copiedPairNext,after]
  cases side <;> rfl

private def copiedPairBegin (offset : ℕ) (side : Bool) (ranks : List ℕ) :
    let live := encodeSteinerUnaryHistoryRankWords ranks
    let tally := copiedPairTallyWord offset
    CopiedPairRun (copiedPairCfg (some (.move .saveOffset)) {live := encodeSteinerUnaryForestCopiedRankPairs offset side ranks})
      (copiedPairCfg (some (.inspect side)) {live := live,offset := tally,previous := tally}) (3*offset+4) := by
  let live := encodeSteinerUnaryHistoryRankWords ranks
  let tail := copiedPairSide side::live
  let tally := copiedPairTallyWord offset
  let first : CopiedPairBuffers := {live := tally++copiedPairBoundary::tail}
  let saved : CopiedPairBuffers := {live := tail,offset := tally}
  let afterSide : CopiedPairBuffers := {live := live,offset := tally}
  let ready := {afterSide with previous := tally}
  have archive := copiedPairSaveCount .saveOffset offset tail first saved rfl rfl (by
    change Function.update (Function.update (copiedPairTapes first) 1 ([]++tally.reverse++[])) 0 tail = _
    rw [List.nil_append,List.append_nil,show tally.reverse = tally from copiedPairTallies_reverse offset]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have direction := copiedPairRead side afterSide
  have initialPrevious := copiedPairCopyCount .start side offset afterSide ready rfl rfl (by
    change Function.update (copiedPairTapes afterSide) 3 (tally.reverse++[]) = _
    rw [List.append_nil,show tally.reverse = tally from copiedPairTallies_reverse offset]
    funext slot; fin_cases slot <;> rfl)
  have run := copiedPairThen (copiedPairThen archive direction) initialPrevious
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def copiedPairInspect (side : Bool) (first : CopiedPairSymbol) (b : CopiedPairBuffers) :
    CopiedPairRun (copiedPairCfg (some (.inspect side)) {b with live := first::b.live})
      (copiedPairCfg (some (.move (.collect side))) {b with live := first::b.live}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let current := {b with live := first::b.live}
  have input : copiedPairTapes current 0 = first::b.live := rfl
  have again : Function.update (copiedPairTapes b) 0 (first::b.live) = copiedPairTapes current :=
    copiedPairUpdateLive b _
  have after : Function.update (copiedPairTapes current) 0 b.live = copiedPairTapes b := by
    funext slot; fin_cases slot <;> rfl
  change some (TM2.stepAux (copiedPairProgram (.inspect side)) none (copiedPairTapes current)) = _
  simp only [copiedPairProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,id_eq,after,Option.isSome_some,Bool.cond_true,
    Option.getD_some,copiedPairNext]
  exact congrArg (fun tapes : Fin 6 → List CopiedPairSymbol =>
    some (⟨some (.move (.collect side)),none,tapes⟩ : steinerUnaryForestCopiedRankPairsMachine.Cfg)) again

private def copiedPairMarkRow (b : CopiedPairBuffers) :
    CopiedPairRun (copiedPairCfg (some .markRow) b)
      (copiedPairCfg (some (.move .prevColumn)) {b with output := copiedPairField::b.output}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (copiedPairProgram .markRow) none (copiedPairTapes b)) = _
  simp only [copiedPairProgram,TM2.stepAux,copiedPairNext,copiedPairUpdateOutput]
  rfl

private def copiedPairMarkColumn (b : CopiedPairBuffers) :
    CopiedPairRun (copiedPairCfg (some .markColumn) b)
      (copiedPairCfg (some (.move (.advance true))) {b with output := copiedPairBoundary::copiedPairField::b.output}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (copiedPairProgram .markColumn) none (copiedPairTapes b)) = _
  simp only [copiedPairProgram,TM2.stepAux,copiedPairNext,copiedPairUpdateOutput]
  rfl

private theorem copiedPairRow_reverse (first second : ℕ) :
    (copiedPairRow (first,second)).reverse =
      copiedPairBoundary::copiedPairField::(copiedPairTallyWord second++copiedPairField::copiedPairTallyWord first) := by
  simp only [copiedPairRow,List.reverse_append,List.reverse_cons,List.reverse_nil,copiedPairTallies_reverse,
    List.append_assoc,List.nil_append,List.cons_append]

private def copiedPairEmit (side : Bool) (previous child : ℕ) (b : CopiedPairBuffers) :
    let before := {b with previous := copiedPairTallyWord previous,child := copiedPairTallyWord child,scratch := []}
    let pair := if side then (previous,child) else (child,previous)
    CopiedPairRun (copiedPairCfg (some (if side then .move .prevRow else .copy .child false)) before)
      (copiedPairCfg (some (.move (.advance side))) {before with previous := [],output := (copiedPairRow pair).reverse++before.output})
      (2*child+previous+4) := by
  let p := copiedPairTallyWord previous
  let c := copiedPairTallyWord child
  let before := {b with previous := p,child := c,scratch := []}
  cases side
  · let withChild := {before with output := c++before.output}
    let marked := {withChild with output := copiedPairField::withChild.output}
    let after := {before with previous := [],output := (copiedPairRow (child,previous)).reverse++before.output}
    have copy := copiedPairCopyCount .child false child before withChild rfl rfl (by
      change Function.update (copiedPairTapes before) 4 (c.reverse++before.output) = _
      rw [show c.reverse = c from copiedPairTallies_reverse child,copiedPairUpdateOutput])
    have mark := copiedPairMarkRow withChild
    have finish := copiedPairMoveAll .prevColumn p marked after rfl rfl (by
      change Function.update (Function.update (copiedPairTapes marked) 4
        ([copiedPairBoundary,copiedPairField]++p.reverse++marked.output)) 3 [] = _
      rw [show p.reverse = p from copiedPairTallies_reverse previous]
      simp only [after,copiedPairRow_reverse,List.append_assoc,List.cons_append,List.nil_append,marked,withChild]
      funext slot; fin_cases slot <;> rfl) rfl rfl
    have run := copiedPairThen (copiedPairThen copy mark) finish
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [p,copiedPairTallyWord,List.length_replicate]
    omega
  · let withParent := {before with previous := [],output := copiedPairField::(p++before.output)}
    let withChild := {withParent with output := c++withParent.output}
    have row := copiedPairMoveAll .prevRow p before withParent rfl rfl (by
      change Function.update (Function.update (copiedPairTapes before) 4 ([copiedPairField]++p.reverse++before.output)) 3 [] = _
      rw [show p.reverse = p from copiedPairTallies_reverse previous,List.append_assoc,List.singleton_append]
      funext slot; fin_cases slot <;> rfl) rfl rfl
    have copy := copiedPairCopyCount .child true child withParent withChild rfl rfl (by
      change Function.update (copiedPairTapes withParent) 4 (c.reverse++withParent.output) = _
      rw [show c.reverse = c from copiedPairTallies_reverse child,copiedPairUpdateOutput])
    have mark := copiedPairMarkColumn withChild
    have run := copiedPairThen (copiedPairThen row copy) mark
    have output : copiedPairBoundary::copiedPairField::withChild.output = (copiedPairRow (previous,child)).reverse++before.output := by
      simp only [copiedPairRow_reverse,withChild,withParent,p,c,List.append_assoc,List.cons_append]
    change CopiedPairRun (copiedPairCfg (some (.move .prevRow)) before) (copiedPairCfg (some (.move (.advance true)))
      {before with previous := [],output := copiedPairBoundary::copiedPairField::withChild.output}) _ at run
    rw [output] at run
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [p,copiedPairTallyWord,List.length_replicate]
    omega

private def copiedPairInspectCount (side : Bool) (n : ℕ) (b : CopiedPairBuffers) :
    let live := copiedPairTallyWord n++copiedPairBoundary::b.live
    CopiedPairRun (copiedPairCfg (some (.inspect side)) {b with live := live})
      (copiedPairCfg (some (.move (.collect side))) {b with live := live}) 1 := by
  cases n with
  | zero => exact copiedPairInspect side copiedPairBoundary b
  | succ n =>
    simpa only [copiedPairTallyWord,List.replicate_succ,List.cons_append] using
      copiedPairInspect side copiedPairTally {b with live := copiedPairTallyWord n++copiedPairBoundary::b.live}

private def copiedPairLoopBuffers (offset previous : ℕ) (ranks : List ℕ) (written : List CopiedPairSymbol) : CopiedPairBuffers where
  live := encodeSteinerUnaryHistoryRankWords ranks
  offset := copiedPairTallyWord offset
  previous := copiedPairTallyWord (offset+previous)
  output := written.reverse

private theorem copiedRankPair_shape (offset : ℕ) (side : Bool) (parent child : ℕ) :
    copiedRankPair offset side parent child = if side then (offset+parent,offset+child) else (offset+child,offset+parent) := by
  cases side <;> rfl

private def copiedPairStep (offset previous rank : ℕ) (side : Bool) (ranks : List ℕ) (written : List CopiedPairSymbol) :
    CopiedPairRun (copiedPairCfg (some (.inspect side)) (copiedPairLoopBuffers offset previous (rank::ranks) written))
      (copiedPairCfg (some (.inspect side)) (copiedPairLoopBuffers offset rank ranks (written++copiedPairRow (copiedRankPair offset side previous rank))))
      (6*offset+4*rank+previous+9) := by
  let clean := copiedPairLoopBuffers offset previous ranks written
  let raw := copiedPairTallyWord rank++copiedPairBoundary::clean.live
  let before := {clean with live := raw}
  let counted := {clean with child := copiedPairTallyWord rank}
  let shifted := {clean with child := copiedPairTallyWord (offset+rank)}
  let row := copiedPairRow (copiedRankPair offset side previous rank)
  let emitted := {shifted with previous := [],output := row.reverse++clean.output}
  let next := {emitted with child := [],previous := copiedPairTallyWord (offset+rank)}
  have inspected := copiedPairInspectCount side rank clean
  have read := copiedPairSaveCount (.collect side) rank clean.live before counted rfl rfl (by
    change Function.update (Function.update (copiedPairTapes before) 2 ([]++(copiedPairTallyWord rank).reverse++[])) 0 clean.live = _
    rw [List.nil_append,List.append_nil,copiedPairTallies_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have addOffset := copiedPairCopyCount .offset side offset counted shifted rfl rfl (by
    change Function.update (copiedPairTapes counted) 2 ((copiedPairTallyWord offset).reverse++copiedPairTallyWord rank) = _
    rw [copiedPairTallies_reverse,copiedPairTallies_add]
    funext slot; fin_cases slot <;> rfl)
  have emit := copiedPairEmit side (offset+previous) (offset+rank) clean
  rw [← copiedRankPair_shape offset side previous rank] at emit
  have advanced := copiedPairMoveAll (.advance side) (copiedPairTallyWord (offset+rank)) emitted next rfl rfl (by
    change Function.update (Function.update (copiedPairTapes emitted) 3
      ([]++(copiedPairTallyWord (offset+rank)).reverse++[])) 2 [] = _
    rw [List.nil_append,List.append_nil,copiedPairTallies_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := copiedPairThen (copiedPairThen (copiedPairThen (copiedPairThen inspected read) addOffset) emit) advanced
  have exactIn : before = copiedPairLoopBuffers offset previous (rank::ranks) written := by
    simp only [before,raw,clean,copiedPairLoopBuffers,copiedPairRanks_cons]
  have exactOut : next = copiedPairLoopBuffers offset rank ranks (written++row) := by
    simp only [next,emitted,shifted,clean,copiedPairLoopBuffers,List.reverse_append]
  change CopiedPairRun (copiedPairCfg (some (.inspect side)) before) (copiedPairCfg (some (.inspect side)) next) _ at run
  rw [exactIn,exactOut] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [copiedPairTallyWord,List.length_replicate]
  omega

private def copiedPairDrop (port : Fin 6) (again after : CopiedPairLabel)
    (on : copiedPairProgram again = copiedPairClear port again after) (word : List CopiedPairSymbol)
    (tapes : Fin 6 → List CopiedPairSymbol) (source : tapes port = word) :
    CopiedPairRun ⟨some again,none,tapes⟩ ⟨some after,none,Function.update tapes port []⟩ (word.length+1) := by
  induction word generalizing tapes with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (copiedPairProgram again) none tapes) = _
    simp only [on,copiedPairClear,TM2.stepAux,source,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,copiedPairNext]
    rfl
  | cons symbol rest ih =>
    let shorter := Function.update tapes port rest
    have tick : CopiedPairRun ⟨some again,none,tapes⟩ ⟨some again,none,shorter⟩ 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (TM2.stepAux (copiedPairProgram again) none tapes) = _
      simp only [on,copiedPairClear,TM2.stepAux,source,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,copiedPairNext]
      rfl
    have tail := ih shorter (Function.update_self _ _ _)
    rw [show Function.update shorter port [] = Function.update tapes port [] by simp only [shorter,Function.update_idem]] at tail
    simpa only [List.length_cons,Nat.add_comm 1] using copiedPairThen tick tail

private def copiedPairInspectEnd (side : Bool) (b : CopiedPairBuffers) (empty : b.live = []) :
    CopiedPairRun (copiedPairCfg (some (.inspect side)) b) (copiedPairCfg (some .clearOffset) b) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have input : copiedPairTapes b 0 = [] := empty
  have again : Function.update (copiedPairTapes b) 0 [] = copiedPairTapes b :=
    (congrArg (Function.update (copiedPairTapes b) 0) input.symm).trans (Function.update_eq_self _ _)
  change some (TM2.stepAux (copiedPairProgram (.inspect side)) none (copiedPairTapes b)) = _
  simp only [copiedPairProgram,TM2.stepAux,input,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,copiedPairNext,again]
  rfl

private def copiedPairFinish (offset previous : ℕ) (side : Bool) (written : List CopiedPairSymbol) :
    CopiedPairRun (copiedPairCfg (some (.inspect side)) (copiedPairLoopBuffers offset previous [] written))
      (copiedPairCfg none {live := written}) (2*offset+previous+written.length+4) := by
  let before := copiedPairLoopBuffers offset previous [] written
  let dropped := {before with offset := []}
  let outputOnly : CopiedPairBuffers := {output := written.reverse}
  have inspect := copiedPairInspectEnd side before rfl
  have clearOffset := copiedPairDrop 1 .clearOffset .clearPrevious rfl (copiedPairTallyWord offset) (copiedPairTapes before) rfl
  have noOffset : Function.update (copiedPairTapes before) 1 [] = copiedPairTapes dropped := by
    funext slot; fin_cases slot <;> rfl
  rw [noOffset] at clearOffset
  have clearPrevious := copiedPairDrop 3 .clearPrevious (.move .emit) rfl (copiedPairTallyWord (offset+previous))
    (copiedPairTapes dropped) rfl
  have noPrevious : Function.update (copiedPairTapes dropped) 3 [] = copiedPairTapes outputOnly := by
    funext slot; fin_cases slot <;> rfl
  rw [noPrevious] at clearPrevious
  have emit := copiedPairMoveAll .emit written.reverse outputOnly {live := written} rfl rfl (by
    change Function.update (Function.update (copiedPairTapes outputOnly) 0 ([]++written.reverse.reverse++[])) 4 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := copiedPairThen (copiedPairThen (copiedPairThen inspect clearOffset) clearPrevious) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [copiedPairTallyWord,List.length_replicate,List.length_reverse]
  omega

private theorem copiedPairOutput_cons (offset previous rank : ℕ) (side : Bool) (rest : List ℕ) :
    encodeSteinerUnaryForestCopiedRankRows (copiedRankPairsFrom offset side previous (rank::rest)) =
      copiedPairRow (copiedRankPair offset side previous rank)++
        encodeSteinerUnaryForestCopiedRankRows (copiedRankPairsFrom offset side rank rest) := rfl

private def copiedPairLoop (offset : ℕ) (side : Bool) (X : ℕ) (hi : offset ≤ X)
    (ranks : List ℕ) (previous : ℕ) (prevFits : previous ≤ X) (fits : ∀ rank ∈ ranks, rank ≤ X)
    (written : List CopiedPairSymbol) :
    let all := written++encodeSteinerUnaryForestCopiedRankRows (copiedRankPairsFrom offset side previous ranks)
    CopiedPairRun (copiedPairCfg (some (.inspect side)) (copiedPairLoopBuffers offset previous ranks written))
      (copiedPairCfg none {live := all}) (ranks.length*(11*X+9)+3*X+all.length+4) := by
  induction ranks generalizing previous written with
  | nil =>
    have run := copiedPairFinish offset previous side written
    simp only [copiedRankPairsFrom,List.zipWith_nil_right,encodeSteinerUnaryForestCopiedRankRows,List.flatMap_nil,
      List.append_nil,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩
  | cons rank rest ih =>
    let row := copiedPairRow (copiedRankPair offset side previous rank)
    have rankFits := fits rank List.mem_cons_self
    have otherFits (value : ℕ) (present : value ∈ rest) : value ≤ X := fits value (List.mem_cons_of_mem rank present)
    have step := copiedPairStep offset previous rank side rest written
    have later := ih rank rankFits otherFits (written++row)
    have run := copiedPairThen step later
    rw [copiedPairOutput_cons,← List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [row,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem copiedPairInputSize (offset : ℕ) (side : Bool) (ranks : List ℕ) :
    (encodeSteinerUnaryForestCopiedRankPairs offset side ranks).length = offset+(encodeSteinerUnaryHistoryRankWords ranks).length+2 := by
  simp only [encodeSteinerUnaryForestCopiedRankPairs,copiedPairTallyWord,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem copiedPairRankSizes (ranks : List ℕ) :
    ranks.length ≤ (encodeSteinerUnaryHistoryRankWords ranks).length ∧
      ∀ rank ∈ ranks, rank ≤ (encodeSteinerUnaryHistoryRankWords ranks).length := by
  induction ranks with
  | nil => simp [copiedPairRanks_nil]
  | cons rank rest ih =>
    rw [copiedPairRanks_cons]
    simp only [List.length_cons,List.length_append,copiedPairTallyWord,List.length_replicate]
    refine ⟨by omega,?_⟩
    intro value member
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have smaller := ih.2 value member
      omega

private theorem copiedPairRowSize (offset previous rank : ℕ) (side : Bool) :
    (copiedPairRow (copiedRankPair offset side previous rank)).length = 2*offset+previous+rank+3 := by
  rw [copiedRankPair_shape]
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,copiedPairRow,List.length_append,List.length_cons,
    List.length_nil,copiedPairTallyWord,List.length_replicate] <;> omega

private theorem copiedPairRows_size_le (offset : ℕ) (side : Bool) (X : ℕ) (offsetFits : offset ≤ X)
    (ranks : List ℕ) (previous : ℕ) (prevFits : previous ≤ X) (fits : ∀ rank ∈ ranks, rank ≤ X) :
    (encodeSteinerUnaryForestCopiedRankRows (copiedRankPairsFrom offset side previous ranks)).length ≤ ranks.length*(4*X+3) := by
  induction ranks generalizing previous with
  | nil => simp [copiedRankPairsFrom,encodeSteinerUnaryForestCopiedRankRows]
  | cons rank rest ih =>
    have rankFits := fits rank List.mem_cons_self
    have restFits (value : ℕ) (member : value ∈ rest) : value ≤ X := fits value (List.mem_cons_of_mem rank member)
    have tailBound := ih rank rankFits restFits
    rw [copiedPairOutput_cons,List.length_append,copiedPairRowSize,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The output has one pair of absolute unary ranks per input row. -/
noncomputable def steinerUnaryForestCopiedRankPairsFrame : Polynomial ℕ :=
  Polynomial.X*(Polynomial.C 4*Polynomial.X+Polynomial.C 3)

theorem steinerUnaryForestCopiedRankPairsAnswer_length_le (offset : ℕ) (side : Bool) (ranks : List ℕ) :
    (steinerUnaryForestCopiedRankPairsAnswer offset side ranks).length ≤
      steinerUnaryForestCopiedRankPairsFrame.eval (encodeSteinerUnaryForestCopiedRankPairs offset side ranks).length := by
  let X := (encodeSteinerUnaryForestCopiedRankPairs offset side ranks).length
  have input : X = offset+(encodeSteinerUnaryHistoryRankWords ranks).length+2 := copiedPairInputSize offset side ranks
  obtain ⟨count,rankSize⟩ := copiedPairRankSizes ranks
  have fits (rank : ℕ) (member : rank ∈ ranks) : rank ≤ X := (rankSize rank member).trans (by omega)
  have bound := copiedPairRows_size_le offset side X (by omega) ranks 0 (by omega) fits
  change _ ≤ steinerUnaryForestCopiedRankPairsFrame.eval X
  simp only [steinerUnaryForestCopiedRankPairsFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

/-- The machine scans each rank once, copies its unary absolute indices, and reverses the result into record order. -/
noncomputable def steinerUnaryForestCopiedRankPairsClock : Polynomial ℕ :=
  Polynomial.X*(Polynomial.C 11*Polynomial.X+Polynomial.C 9)+steinerUnaryForestCopiedRankPairsFrame+
    Polynomial.C 6*Polynomial.X+Polynomial.C 8

/-- Return the exact sequence of capacity-address records in polynomial time. -/
noncomputable def steinerUnaryForestCopiedRankPairsMachine_run (offset : ℕ) (side : Bool) (ranks : List ℕ) :
    let raw := encodeSteinerUnaryForestCopiedRankPairs offset side ranks
    TM2OutputsInTime steinerUnaryForestCopiedRankPairsMachine raw (some (steinerUnaryForestCopiedRankPairsAnswer offset side ranks))
      (steinerUnaryForestCopiedRankPairsClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestCopiedRankPairs offset side ranks
  let out := steinerUnaryForestCopiedRankPairsAnswer offset side ranks
  let X := raw.length
  have input : X = offset+(encodeSteinerUnaryHistoryRankWords ranks).length+2 := copiedPairInputSize offset side ranks
  have offsetFits : offset ≤ X := by omega
  obtain ⟨count,rankSize⟩ := copiedPairRankSizes ranks
  have fits (rank : ℕ) (member : rank ∈ ranks) : rank ≤ X := (rankSize rank member).trans (by omega)
  have first := copiedPairBegin offset side ranks
  have pairs := copiedPairLoop offset side X offsetFits ranks 0 (Nat.zero_le _) fits []
  have run := copiedPairThen first pairs
  have initial : copiedPairCfg (some (.move .saveOffset)) {live := raw} = initList steinerUnaryForestCopiedRankPairsMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (CopiedPairLabel.move .saveOffset)) none)
    funext slot; fin_cases slot <;> rfl
  have final : copiedPairCfg none {live := out} = haltList steinerUnaryForestCopiedRankPairsMachine out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  change CopiedPairRun (copiedPairCfg (some (.move .saveOffset)) {live := raw}) (copiedPairCfg none {live := out}) _ at run
  rw [initial,final] at run
  have outFits : out.length ≤ steinerUnaryForestCopiedRankPairsFrame.eval X := steinerUnaryForestCopiedRankPairsAnswer_length_le offset side ranks
  have loopFits : ranks.length*(11*X+9) ≤ X*(11*X+9) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 3*offset+4+(ranks.length*(11*X+9)+3*X+out.length+4) ≤ steinerUnaryForestCopiedRankPairsClock.eval X
  simp only [steinerUnaryForestCopiedRankPairsClock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The native capacity-address scan is polynomial in the encoded offset and prefix ranks. -/
noncomputable def steinerUnaryForestCopiedRankPairsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : ℕ × Bool × List ℕ => encodeSteinerUnaryForestCopiedRankPairs input.1 input.2.1 input.2.2)
      id (fun input => steinerUnaryForestCopiedRankPairsAnswer input.1 input.2.1 input.2.2) where
  tm := steinerUnaryForestCopiedRankPairsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestCopiedRankPairsClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestCopiedRankPairsMachine_run input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
