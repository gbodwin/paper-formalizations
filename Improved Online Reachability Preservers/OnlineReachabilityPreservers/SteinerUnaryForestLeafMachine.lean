import OnlineReachabilityPreservers.SteinerForestRankQueries
import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Recognize the copied leaf of an entry or exit attachment from its decoded record. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The expected orientation, forest height, terminal label and candidate copied vertex. -/
structure SteinerForestLeafInput where
  outward : Bool
  height : ℕ
  terminal : ℕ
  candidate : SteinerForestRankFields

/-- Check the copied layer, orientation, full depth and final original label. -/
def steinerForestCopiedLeafTest (input : SteinerForestLeafInput) : Bool :=
  decide (input.candidate.layer = 0 ∧ input.candidate.outward = input.outward ∧
    input.candidate.history.length = input.height ∧ input.candidate.originalLabel = input.terminal)

/-- The leaf test supplies exactly the copied-vertex part of the entry predicate. -/
theorem steinerForestFieldsEntry_iff_copiedLeafTest (height terminal : ℕ) (left right : SteinerForestRankFields) :
    steinerForestFieldsEntry height terminal left right ↔
      left = ⟨1,terminal,false,[]⟩ ∧ steinerForestCopiedLeafTest ⟨false,height,terminal,right⟩ = true := by
  simp only [steinerForestFieldsEntry,steinerForestCopiedLeafTest,decide_eq_true_eq]

/-- The leaf test supplies exactly the copied-vertex part of the exit predicate. -/
theorem steinerForestFieldsExit_iff_copiedLeafTest (height terminal : ℕ) (left right : SteinerForestRankFields) :
    steinerForestFieldsExit height terminal left right ↔
      right = ⟨2,terminal,true,[]⟩ ∧ steinerForestCopiedLeafTest ⟨true,height,terminal,left⟩ = true := by
  simp only [steinerForestFieldsExit,steinerForestCopiedLeafTest,decide_eq_true_eq]

private abbrev LeafSymbol := Option Bool
private def leafTally : LeafSymbol := some true
private def leafMark : LeafSymbol := some false
private def leafUnary (n : ℕ) : List LeafSymbol := List.replicate n leafTally

/-- The requested side and two marked unary values precede the exact decoded vertex word. -/
def encodeSteinerUnaryForestLeaf (input : SteinerForestLeafInput) : List (Option Bool) :=
  some input.outward :: (leafUnary input.height++none::
    (leafUnary input.terminal++none::encodeSteinerUnaryForestVertexFields input.candidate))

/-- The single output bit records whether the copied vertex is the matching leaf. -/
def steinerUnaryForestLeafAnswer (input : SteinerForestLeafInput) : List (Option Bool) :=
  [some (steinerForestCopiedLeafTest input)]

private inductive LeafLabel where
  | direction | height (outward : Bool) | terminal (outward : Bool) | layer (outward : Bool)
  | root (outward : Bool) | side (outward : Bool) | next | clear | label | compare | reject
  deriving Fintype

private abbrev LeafRegister := Option LeafSymbol × Option LeafSymbol
private abbrev LeafTapes := Fin 5 → List LeafSymbol
private abbrev LeafCode := StackMachineTag.Program (Fin 5) LeafSymbol LeafLabel LeafRegister

private def leafInitial : LeafRegister := (none,none)
private def leafRecord (seen : Option LeafSymbol) : LeafRegister := (seen,none)
private def leafGoto (state : LeafLabel) : LeafCode :=
  load (fun _ => leafInitial) (goto fun _ => state)
private def leafRead (slot : Fin 5) (code : LeafCode) : LeafCode :=
  pop slot (fun _ => leafRecord) code

private def leafDrain : StackTapeDrain (Fin 5) LeafSymbol LeafLabel LeafRegister where
  ports := List.finRange 5
  complete := List.mem_finRange
  output := 4
  mark := leafMark
  again := .reject
  initial := leafInitial
  record := leafRecord
  read := Prod.fst
  read_record _ := rfl

private inductive LeafMove where
  | height (outward : Bool) | terminal (outward : Bool) | root (outward : Bool) | label

private def leafDestination : LeafMove → Fin 5
  | .height _ => 1
  | .terminal _ => 2
  | .root _ | .label => 3

private def leafDelimiter : LeafMove → LeafSymbol
  | .label => leafMark
  | _ => none

private def leafFrom : LeafMove → LeafLabel
  | .height outward => .height outward
  | .terminal outward => .terminal outward
  | .root outward => .root outward
  | .label => .label

private def leafAfter : LeafMove → LeafLabel
  | .height outward => .terminal outward
  | .terminal outward => .layer outward
  | .root outward => .side outward
  | .label => .next

private def leafMove (phase : LeafMove) : StackPrefixMove (Fin 5) LeafSymbol LeafLabel LeafRegister where
  source := 0
  destination := leafDestination phase
  apart := by cases phase <;> decide +revert
  delimiter := some (leafDelimiter phase)
  insert := []
  again := leafFrom phase
  after := some (leafAfter phase)
  initial := leafInitial
  record := leafRecord
  read := Prod.fst
  read_record _ := rfl

private def leafCheckSide (outward : Bool) : LeafCode :=
  leafRead 0 <| branch (fun r => r.1 == some (if outward then leafTally else none))
    (if outward then leafRead 0 <| branch (fun r => r.1 == some none) (leafGoto .next) (leafGoto .reject)
      else leafGoto .next)
    (leafGoto .reject)

private def leafProgram : LeafLabel → LeafCode
  | .direction => leafRead 0 <| branch (fun r => r.1 == some leafTally)
      (leafGoto (.height true)) (leafGoto (.height false))
  | .height outward => (leafMove (.height outward)).code
  | .terminal outward => (leafMove (.terminal outward)).code
  | .layer outward => leafRead 0 <| branch (fun r => r.1 == some none) (leafGoto (.root outward)) (leafGoto .reject)
  | .root outward => (leafMove (.root outward)).code
  | .side outward => leafCheckSide outward
  | .next => peek 0 (fun _ => leafRecord) <| branch (fun r => r.1.isSome)
      (leafRead 1 <| branch (fun r => r.1.isSome) (leafGoto .clear) (leafGoto .reject))
      (peek 1 (fun _ => leafRecord) <| branch (fun r => r.1.isNone) (leafGoto .compare) (leafGoto .reject))
  | .clear => leafRead 3 <| branch (fun r => r.1.isSome) (leafGoto .clear) (leafGoto .label)
  | .label => (leafMove .label).code
  | .compare => leafRead 2 <| pop 3 (fun r seen => (r.1,seen)) <|
      branch (fun r => r.1.isSome && r.2.isSome) (leafGoto .compare) <|
        branch (fun r => r.1.isNone && r.2.isNone)
          (push 4 (fun _ => leafTally) (load (fun _ => leafInitial) halt)) (leafGoto .reject)
  | .reject => leafDrain.code

/-- Consume one height tally per history label, retaining the last label or the root for an empty history. -/
abbrev steinerUnaryForestLeafMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := LeafSymbol
  Λ := LeafLabel
  σ := LeafRegister
  m := leafProgram
  main := .direction
  initialState := leafInitial

private def leafTapes (raw depth terminal label answer : List LeafSymbol) : LeafTapes :=
  ![raw,depth,terminal,label,answer]

private def leafCfg (state : Option LeafLabel) (raw depth terminal label answer : List LeafSymbol) :
    steinerUnaryForestLeafMachine.Cfg :=
  ⟨state,leafInitial,leafTapes raw depth terminal label answer⟩

private abbrev LeafRun (a b : steinerUnaryForestLeafMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestLeafMachine.step a (some b) time

private def leafOne {a b : steinerUnaryForestLeafMachine.Cfg}
    (step : steinerUnaryForestLeafMachine.step a = some b) : LeafRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def leafThen {a b c : steinerUnaryForestLeafMachine.Cfg} {x y : ℕ}
    (first : LeafRun a b x) (next : LeafRun b c y) : LeafRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def leafWithin {a b : steinerUnaryForestLeafMachine.Cfg} {x y : ℕ}
    (run : LeafRun a b x) (fits : x ≤ y) : LeafRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem leafCfg_ext {a b : steinerUnaryForestLeafMachine.Cfg}
    (state : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem leafMoveCode (phase : LeafMove) :
    leafProgram (leafMove phase).again = (leafMove phase).code := by cases phase <;> rfl

private def leafTransfer (phase : LeafMove) (count : ℕ) (tail : List LeafSymbol) (first last : LeafTapes)
    (input : first 0 = leafUnary count++leafDelimiter phase::tail)
    (tapes : (leafMove phase).afterTapes (leafUnary count) (leafDelimiter phase::tail) first = last) :
    LeafRun ⟨some (leafFrom phase),leafInitial,first⟩ ⟨some (leafAfter phase),leafInitial,last⟩ (count+1) := by
  have tally : (leafMove phase).accept (some leafTally) = true := by cases phase <;> rfl
  have mark : (leafMove phase).accept (leafDelimiter phase::tail).head? = false := by cases phase <;> rfl
  have move := (leafMove phase).runUnary (leafMoveCode phase) leafTally count (leafDelimiter phase::tail) first
    input tally mark
  unfold leafUnary at tapes
  rw [tapes] at move
  exact move

private noncomputable def leafReject (raw depth terminal label : List LeafSymbol) :
    LeafRun (leafCfg (some .reject) raw depth terminal label []) (leafCfg none [] [] [] [] [leafMark])
      (raw.length+depth.length+terminal.length+label.length+1) := by
  let first := leafTapes raw depth terminal label []
  have run := leafDrain.run (host := leafProgram) rfl first
  have size : StackTapeDrain.mass first = raw.length+depth.length+terminal.length+label.length := by
    simp only [first,StackTapeDrain.mass,Fin.sum_univ_succ,Fin.sum_univ_zero,leafTapes,Matrix.cons_val_zero,
      Matrix.cons_val_succ,List.length_nil]
    omega
  have output : (⟨none,leafInitial,Function.update (fun _ : Fin 5 => ([] : List LeafSymbol)) 4 [leafMark]⟩ :
      steinerUnaryForestLeafMachine.Cfg) = leafCfg none [] [] [] [] [leafMark] := by
    apply leafCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  change EvalsToInTime steinerUnaryForestLeafMachine.step _ (some (⟨none,leafInitial,
    Function.update (fun _ : Fin 5 => []) 4 [leafMark]⟩ : steinerUnaryForestLeafMachine.Cfg)) _ at run
  rw [size,output] at run
  exact run

private theorem leafCompareStep (terminal label : List LeafSymbol) :
    let bothEmpty := terminal.isEmpty && label.isEmpty
    let bothLive := !terminal.isEmpty && !label.isEmpty
    steinerUnaryForestLeafMachine.step (leafCfg (some .compare) [] [] terminal label []) =
      some (leafCfg (if bothEmpty then none else some (if bothLive then .compare else .reject))
        [] [] terminal.tail label.tail (if bothEmpty then [leafTally] else [])) := by
  cases terminal <;> cases label <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private noncomputable def leafCompare (terminal label : ℕ) :
    LeafRun (leafCfg (some .compare) [] [] (leafUnary terminal) (leafUnary label) [])
      (leafCfg none [] [] [] [] [some (decide (label = terminal))]) (terminal+label+2) := by
  induction terminal generalizing label with
  | zero =>
    cases label with
    | zero =>
      have run := leafOne (leafCompareStep [] [])
      exact leafWithin run (by decide)
    | succ label =>
      have start := leafOne (leafCompareStep [] (leafUnary (label+1)))
      have clear := leafReject [] [] [] (leafUnary label)
      apply leafWithin (leafThen start clear)
      simp only [leafUnary,List.length_replicate,List.length_nil]
      omega
  | succ terminal ih =>
    cases label with
    | zero =>
      have start := leafOne (leafCompareStep (leafUnary (terminal+1)) [])
      have clear := leafReject [] [] (leafUnary terminal) []
      apply leafWithin (leafThen start clear)
      simp only [leafUnary,List.length_replicate,List.length_nil]
      omega
    | succ label =>
      have start := leafOne (leafCompareStep (leafUnary (terminal+1)) (leafUnary (label+1)))
      simp only [Nat.succ.injEq]
      exact leafWithin (leafThen start (ih label)) (by omega)

private theorem leafNextStep (raw depth terminal label : List LeafSymbol) :
    steinerUnaryForestLeafMachine.step (leafCfg (some .next) raw depth terminal label []) =
      some (leafCfg (some (if raw.isEmpty then (if depth.isEmpty then .compare else .reject)
          else if depth.isEmpty then .reject else .clear))
        raw (if raw.isEmpty then depth else depth.tail) terminal label []) := by
  cases raw <;> cases depth <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private theorem leafClearStep (raw depth terminal label : List LeafSymbol) :
    steinerUnaryForestLeafMachine.step (leafCfg (some .clear) raw depth terminal label []) =
      some (leafCfg (some (if label.isEmpty then .label else .clear)) raw depth terminal label.tail []) := by
  cases label <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private def leafClear (raw depth terminal label : List LeafSymbol) :
    LeafRun (leafCfg (some .clear) raw depth terminal label [])
      (leafCfg (some .label) raw depth terminal [] []) (label.length+1) := by
  induction label with
  | nil => exact leafOne (leafClearStep raw depth terminal [])
  | cons value rest ih =>
    have run := leafThen (leafOne (leafClearStep raw depth terminal (value::rest))) ih
    exact leafWithin run (by simp only [List.length_cons]; omega)

private def leafReadLabel (count : ℕ) (tail depth terminal : List LeafSymbol) :
    LeafRun (leafCfg (some .label) (leafUnary count++leafMark::tail) depth terminal [] [])
      (leafCfg (some .next) tail depth terminal (leafUnary count) []) (count+1) := by
  refine leafTransfer .label count tail (leafTapes (leafUnary count++leafMark::tail) depth terminal [] [])
    (leafTapes tail depth terminal (leafUnary count) []) rfl ?_
  funext i
  fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate

private def leafHistoryTest (depth terminal previous : ℕ) (history : List ℕ) : Bool :=
  decide (history.length = depth ∧ history.getLastD previous = terminal)

private theorem leafHistoryCons (label : ℕ) (history : List ℕ) :
    encodeSteinerUnaryHistoryLabels (label::history) = leafUnary label++leafMark::encodeSteinerUnaryHistoryLabels history :=
  rfl

private theorem leafHistoryTest_cons (depth terminal previous label : ℕ) (history : List ℕ) :
    leafHistoryTest (depth+1) terminal previous (label::history) = leafHistoryTest depth terminal label history := by
  simp only [leafHistoryTest,List.length_cons,Nat.succ.injEq,List.getLastD_cons]

private noncomputable def leafHistoryRun (depth terminal previous : ℕ) (history : List ℕ) :
    let word := encodeSteinerUnaryHistoryLabels history
    LeafRun (leafCfg (some .next) word (leafUnary depth) (leafUnary terminal) (leafUnary previous) [])
      (leafCfg none [] [] [] [] [some (leafHistoryTest depth terminal previous history)])
      (3*word.length+depth+2*terminal+2*previous+4) := by
  induction history generalizing depth previous with
  | nil =>
    cases depth with
    | zero =>
      have start := leafOne (leafNextStep [] [] (leafUnary terminal) (leafUnary previous))
      have equal := leafCompare terminal previous
      simp only [leafHistoryTest,List.length_nil,List.getLastD_nil,eq_self,true_and]
      exact leafWithin (leafThen start equal) (by omega)
    | succ depth =>
      have start := leafOne (leafNextStep [] (leafUnary (depth+1)) (leafUnary terminal) (leafUnary previous))
      have clear := leafReject [] (leafUnary (depth+1)) (leafUnary terminal) (leafUnary previous)
      simp [leafHistoryTest,encodeSteinerUnaryHistoryLabels]
      apply leafWithin (leafThen start clear)
      simp only [leafUnary,List.length_replicate,List.length_nil]
      omega
  | cons label tail ih =>
    let rest := encodeSteinerUnaryHistoryLabels tail
    let raw := leafUnary label++leafMark::rest
    have live : raw.isEmpty = false := by cases label <;> rfl
    have size : raw.length = label+rest.length+1 := by
      simp only [raw,leafUnary,List.length_append,List.length_replicate,List.length_cons]
      omega
    rw [leafHistoryCons]
    change LeafRun (leafCfg (some .next) raw (leafUnary depth) (leafUnary terminal) (leafUnary previous) [])
      (leafCfg none [] [] [] [] [some (leafHistoryTest depth terminal previous (label::tail))])
      (3*raw.length+depth+2*terminal+2*previous+4)
    cases depth with
    | zero =>
      have start := leafOne (leafNextStep raw [] (leafUnary terminal) (leafUnary previous))
      simp only [live,Bool.false_eq_true,List.isEmpty_nil,ite_false,ite_true,List.tail_nil] at start
      have clear := leafReject raw [] (leafUnary terminal) (leafUnary previous)
      simp only [leafHistoryTest,List.length_cons,Nat.succ_ne_zero,false_and,decide_false]
      apply leafWithin (leafThen start clear)
      simp only [leafUnary,List.length_replicate,List.length_nil]
      omega
    | succ depth =>
      have start := leafOne (leafNextStep raw (leafUnary (depth+1)) (leafUnary terminal) (leafUnary previous))
      have depthLive : (leafUnary (depth+1)).isEmpty = false := rfl
      simp only [live,depthLive,Bool.false_eq_true,ite_false] at start
      have clear := leafClear raw (leafUnary depth) (leafUnary terminal) (leafUnary previous)
      have labelRead := leafReadLabel label rest (leafUnary depth) (leafUnary terminal)
      have evaluate := ih depth label
      rw [leafHistoryTest_cons]
      apply leafWithin (leafThen (leafThen (leafThen start clear) labelRead) evaluate)
      simp only [leafUnary,List.length_replicate]
      change 1+(previous+1)+(label+1)+(3*rest.length+depth+2*terminal+2*label+4) ≤ _
      omega

private def leafSideWord (outward : Bool) : List LeafSymbol :=
  if outward then [leafTally,none] else [none]

private def leafVertexTail (root : ℕ) (outward : Bool) (history : List LeafSymbol) : List LeafSymbol :=
  leafUnary root++none::(leafSideWord outward++history)

private theorem leafVertexWord (layer root : ℕ) (outward : Bool) (history : List ℕ) :
    encodeSteinerUnaryForestVertexFields ⟨layer,root,outward,history⟩ =
      leafUnary layer++none::leafVertexTail root outward (encodeSteinerUnaryHistoryLabels history) := by
  change (leafUnary layer++none::(leafUnary root++none::(leafUnary (if outward then 1 else 0)++[none])))++
    encodeSteinerUnaryHistoryLabels history = _
  simp only [leafVertexTail,leafSideWord,List.cons_append,List.append_assoc,List.nil_append]
  cases outward <;> rfl

private theorem leafVertexLength (layer root : ℕ) (outward : Bool) (history : List ℕ) :
    (encodeSteinerUnaryForestVertexFields ⟨layer,root,outward,history⟩).length =
      layer+root+(leafSideWord outward).length+(encodeSteinerUnaryHistoryLabels history).length+2 := by
  rw [leafVertexWord]
  simp only [leafVertexTail,List.length_append,List.length_cons,leafUnary,List.length_replicate]
  omega

private theorem leafDirectionStep (outward : Bool) (tail : List LeafSymbol) :
    steinerUnaryForestLeafMachine.step (leafCfg (some .direction) (some outward::tail) [] [] [] []) =
      some (leafCfg (some (.height outward)) tail [] [] [] []) := by
  cases outward <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private def leafPrepare (outward : Bool) (height terminal : ℕ) (word : List LeafSymbol) :
    LeafRun (leafCfg (some .direction) (some outward::(leafUnary height++none::(leafUnary terminal++none::word))) [] [] [] [])
      (leafCfg (some (.layer outward)) word (leafUnary height) (leafUnary terminal) [] []) (height+terminal+3) := by
  let H := leafUnary height
  let T := leafUnary terminal
  let first := leafTapes (H++none::(T++none::word)) [] [] [] []
  let middle := leafTapes (T++none::word) H [] [] []
  let last := leafTapes word H T [] []
  have direction := leafOne (leafDirectionStep outward (H++none::(T++none::word)))
  have h := leafTransfer (.height outward) height (T++none::word) first middle rfl (by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate)
  have t := leafTransfer (.terminal outward) terminal word middle last rfl (by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate)
  exact leafWithin (leafThen (leafThen direction h) t) (by omega)

private theorem leafLayerStep (outward : Bool) (layer : ℕ) (tail depth terminal : List LeafSymbol) :
    let raw := leafUnary layer++none::tail
    steinerUnaryForestLeafMachine.step (leafCfg (some (.layer outward)) raw depth terminal [] []) =
      some (leafCfg (some (if layer = 0 then .root outward else .reject)) raw.tail depth terminal [] []) := by
  cases layer <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private def leafReadRoot (outward : Bool) (root : ℕ) (tail depth terminal : List LeafSymbol) :
    LeafRun (leafCfg (some (.root outward)) (leafUnary root++none::tail) depth terminal [] [])
      (leafCfg (some (.side outward)) tail depth terminal (leafUnary root) []) (root+1) := by
  refine leafTransfer (.root outward) root tail (leafTapes (leafUnary root++none::tail) depth terminal [] [])
    (leafTapes tail depth terminal (leafUnary root) []) rfl ?_
  funext i
  fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate

private theorem leafSideStep (outward actual : Bool) (history depth terminal root : List LeafSymbol) :
    steinerUnaryForestLeafMachine.step
      (leafCfg (some (.side outward)) (leafSideWord actual++history) depth terminal root []) =
      some (leafCfg (some (if actual = outward then .next else .reject))
        (if actual && !outward then none::history else history) depth terminal root []) := by
  cases outward <;> cases actual <;> apply congrArg some <;> apply leafCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private theorem leafSideTailLength_le (outward actual : Bool) (history : List LeafSymbol) :
    (if actual && !outward then none::history else history).length ≤ history.length+1 := by
  split
  · exact le_rfl
  · omega

private noncomputable def leafEvaluate (outward : Bool) (height terminal layer root : ℕ) (side : Bool) (history : List ℕ) :
    let input : SteinerForestLeafInput := ⟨outward,height,terminal,⟨layer,root,side,history⟩⟩
    let word := encodeSteinerUnaryForestVertexFields input.candidate
    LeafRun (leafCfg (some (.layer outward)) word (leafUnary height) (leafUnary terminal) [] [])
      (leafCfg none [] [] [] [] (steinerUnaryForestLeafAnswer input)) (5*word.length+height+2*terminal+10) := by
  let input : SteinerForestLeafInput := ⟨outward,height,terminal,⟨layer,root,side,history⟩⟩
  let raw := encodeSteinerUnaryForestVertexFields input.candidate
  let H := encodeSteinerUnaryHistoryLabels history
  let tail := leafVertexTail root side H
  let depth := leafUnary height
  let target := leafUnary terminal
  have shape : raw = leafUnary layer++none::tail := leafVertexWord layer root side history
  have size : raw.length = layer+root+(leafSideWord side).length+H.length+2 :=
    leafVertexLength layer root side history
  have start := leafOne (leafLayerStep outward layer tail depth target)
  change LeafRun (leafCfg (some (.layer outward)) (leafUnary layer++none::tail) depth target [] [])
    (leafCfg (some (if layer = 0 then .root outward else .reject)) (leafUnary layer++none::tail).tail depth target [] []) 1 at start
  rw [← shape] at start
  change LeafRun (leafCfg (some (.layer outward)) raw depth target [] [])
    (leafCfg none [] [] [] [] (steinerUnaryForestLeafAnswer input)) (5*raw.length+height+2*terminal+10)
  by_cases copied : layer = 0
  · have remainder : raw.tail = tail := by rw [shape,copied]; rfl
    rw [ite_eq_left copied,remainder] at start
    have rootRead := leafReadRoot outward root (leafSideWord side++H) depth target
    have check := leafOne (leafSideStep outward side H depth target (leafUnary root))
    by_cases direction : side = outward
    · have retained : (if side && !outward then none::H else H) = H := by rw [direction]; cases outward <;> rfl
      rw [ite_eq_left direction,retained] at check
      have after := leafHistoryRun height terminal root history
      have exactAnswer : steinerUnaryForestLeafAnswer input = [some (leafHistoryTest height terminal root history)] := by
        simp [steinerUnaryForestLeafAnswer,steinerForestCopiedLeafTest,input,copied,direction,leafHistoryTest,
          SteinerForestRankFields.originalLabel]
      rw [exactAnswer]
      apply leafWithin (leafThen (leafThen (leafThen start rootRead) check) after)
      change 1+(root+1)+1+(3*H.length+height+2*terminal+2*root+4) ≤ _
      omega
    · rw [ite_eq_right direction] at check
      let remaining := if side && !outward then none::H else H
      have unread : remaining.length ≤ H.length+1 := leafSideTailLength_le outward side H
      have clear := leafReject remaining depth target (leafUnary root)
      have exactAnswer : steinerUnaryForestLeafAnswer input = [leafMark] := by
        simp [steinerUnaryForestLeafAnswer,steinerForestCopiedLeafTest,input,direction,leafMark]
      rw [exactAnswer]
      apply leafWithin (leafThen (leafThen (leafThen start rootRead) check) clear)
      simp only [depth,target,leafUnary,List.length_replicate]
      omega
  · rw [ite_eq_right copied] at start
    have clear := leafReject raw.tail depth target []
    have unread : raw.tail.length ≤ raw.length := by rw [List.length_tail]; omega
    have exactAnswer : steinerUnaryForestLeafAnswer input = [leafMark] := by
      simp [steinerUnaryForestLeafAnswer,steinerForestCopiedLeafTest,input,copied,leafMark]
    rw [exactAnswer]
    apply leafWithin (leafThen start clear)
    simp only [depth,target,leafUnary,List.length_replicate,List.length_nil]
    omega

private theorem leafInit (input : List LeafSymbol) :
    initList steinerUnaryForestLeafMachine input = leafCfg (some .direction) input [] [] [] [] := by
  apply leafCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem leafDone (result : List LeafSymbol) :
    haltList steinerUnaryForestLeafMachine result = leafCfg none [] [] [] [] result := by
  apply leafCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

/-- The native test returns the exact copied leaf bit in linear time. -/
noncomputable def steinerUnaryForestLeafMachine_run (input : SteinerForestLeafInput) :
    let word := encodeSteinerUnaryForestLeaf input
    TM2OutputsInTime steinerUnaryForestLeafMachine word (some (steinerUnaryForestLeafAnswer input))
      (6*word.length+20) := by
  rcases input with ⟨outward,height,terminal,⟨layer,root,side,history⟩⟩
  let input : SteinerForestLeafInput := ⟨outward,height,terminal,⟨layer,root,side,history⟩⟩
  let row := encodeSteinerUnaryForestVertexFields input.candidate
  let X := (encodeSteinerUnaryForestLeaf input).length
  have size : X = height+terminal+row.length+3 := by
    change (some outward::(leafUnary height++none::(leafUnary terminal++none::row))).length = _
    simp only [List.length_cons,List.length_append,leafUnary,List.length_replicate]
    omega
  have start := leafPrepare outward height terminal row
  have checked := leafEvaluate outward height terminal layer root side history
  change LeafRun (initList _ _) (haltList _ _) (6*X+20)
  rw [leafInit,leafDone]
  apply leafWithin (leafThen start checked)
  change height+terminal+3+(5*row.length+height+2*terminal+10) ≤ 6*X+20
  omega

/-- The full depth and final label checks are uniformly linear in the encoded leaf frame. -/
noncomputable def steinerUnaryForestLeafMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestLeaf id steinerUnaryForestLeafAnswer where
  tm := steinerUnaryForestLeafMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 6*Polynomial.X+Polynomial.C 20
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryForestLeafMachine_run input

end OnlineReachabilityPreservers
