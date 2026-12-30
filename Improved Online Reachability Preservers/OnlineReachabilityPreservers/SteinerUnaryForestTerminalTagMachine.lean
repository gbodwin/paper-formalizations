import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestLeafMachine

/-! Check all fields of a request's source or sink tag. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The expected tag side, request terminal and decoded candidate record. -/
structure SteinerForestTerminalTagInput where
  outward : Bool
  terminal : ℕ
  candidate : SteinerForestRankFields

/-- Source tags are inward in layer one. Sink tags are outward in layer two. -/
def steinerForestTerminalTagLayer (outward : Bool) : ℕ :=
  if outward then 2 else 1

/-- The entire record must be the designated source or sink tag. -/
def steinerForestTerminalTagTest (input : SteinerForestTerminalTagInput) : Bool :=
  decide (input.candidate = ⟨steinerForestTerminalTagLayer input.outward,input.terminal,input.outward,[]⟩)

private abbrev TerminalTagSymbol := Option Bool
private def terminalTagTally : TerminalTagSymbol := some true
private def terminalTagMark : TerminalTagSymbol := some false
private def terminalTagUnary (value : ℕ) : List TerminalTagSymbol := List.replicate value terminalTagTally

/-- The requested side and terminal precede the candidate's exact decoded record. -/
def encodeSteinerUnaryForestTerminalTag (input : SteinerForestTerminalTagInput) : List (Option Bool) :=
  some input.outward :: (terminalTagUnary input.terminal++none::encodeSteinerUnaryForestVertexFields input.candidate)

/-- Return one bit for equality to the designated tag. -/
def steinerUnaryForestTerminalTagAnswer (input : SteinerForestTerminalTagInput) : List (Option Bool) :=
  [some (steinerForestTerminalTagTest input)]

private def terminalTagAsLeaf (input : SteinerForestTerminalTagInput) : SteinerForestLeafInput :=
  ⟨input.outward,0,input.terminal,{input.candidate with layer := 0}⟩

private theorem terminalTagTest_of_layer (input : SteinerForestTerminalTagInput)
    (layer : input.candidate.layer = steinerForestTerminalTagLayer input.outward) :
    steinerForestTerminalTagTest input = steinerForestCopiedLeafTest (terminalTagAsLeaf input) := by
  rcases input with ⟨outward,terminal,⟨actual,root,side,history⟩⟩
  change actual = steinerForestTerminalTagLayer outward at layer
  subst actual
  cases history <;> simp [steinerForestTerminalTagTest,steinerForestCopiedLeafTest,terminalTagAsLeaf,
    SteinerForestRankFields.originalLabel,and_comm]

private abbrev TerminalTagLeaf := steinerUnaryForestLeafMachine
private instance : Fintype TerminalTagLeaf.Λ := TerminalTagLeaf.ΛFin
private instance : Fintype TerminalTagLeaf.σ := TerminalTagLeaf.σFin

private inductive TerminalTagLabel where
  | direction | terminal (outward : Bool) | layer (outward : Bool) | restore (outward : Bool)
  | leaf (state : TerminalTagLeaf.Λ) | finish | reject
  deriving Fintype

private abbrev TerminalTagRegister := Option TerminalTagSymbol × TerminalTagLeaf.σ
private abbrev TerminalTagTapes := Fin 5 → List TerminalTagSymbol
private abbrev TerminalTagCode :=
  StackMachineTag.Program (Fin 5) TerminalTagSymbol TerminalTagLabel TerminalTagRegister

private def terminalTagRecord (seen : Option TerminalTagSymbol) : TerminalTagRegister :=
  (seen,TerminalTagLeaf.initialState)
private def terminalTagInitial : TerminalTagRegister := terminalTagRecord none
private def terminalTagGoto (state : TerminalTagLabel) : TerminalTagCode :=
  load (fun _ => terminalTagInitial) (goto fun _ => state)
private def terminalTagRead (code : TerminalTagCode) : TerminalTagCode :=
  pop 0 (fun _ => terminalTagRecord) code

private def terminalTagDrain : StackTapeDrain (Fin 5) TerminalTagSymbol TerminalTagLabel TerminalTagRegister where
  ports := List.finRange 5
  complete := List.mem_finRange
  output := 4
  mark := terminalTagMark
  again := .reject
  initial := terminalTagInitial
  record := terminalTagRecord
  read := Prod.fst
  read_record _ := rfl

private def terminalTagMove (outward restore : Bool) :
    StackPrefixMove (Fin 5) TerminalTagSymbol TerminalTagLabel TerminalTagRegister where
  source := if restore then 1 else 0
  destination := if restore then 0 else 1
  apart := by cases restore <;> decide
  delimiter := if restore then none else some none
  insert := if restore then [some outward,none] else []
  again := if restore then .restore outward else .terminal outward
  after := some (if restore then .leaf TerminalTagLeaf.main else .layer outward)
  initial := terminalTagInitial
  record := terminalTagRecord
  read := Prod.fst
  read_record _ := rfl

private def terminalTagCheckLayer : ℕ → TerminalTagCode → TerminalTagCode
  | 0,accept => terminalTagRead <| branch (fun seen => seen.1 == some none) accept (terminalTagGoto .reject)
  | count+1,accept => terminalTagRead <| branch (fun seen => seen.1 == some terminalTagTally)
      (terminalTagCheckLayer count accept) (terminalTagGoto .reject)

private def terminalTagLeafTag :
    StackMachineTag TerminalTagSymbol TerminalTagSymbol TerminalTagLeaf.Λ TerminalTagLabel
      TerminalTagLeaf.σ TerminalTagRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .leaf
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalTagSlots : Fin 5 ↪ Fin 5 := (Equiv.refl (Fin 5)).toEmbedding

private def terminalTagProgram : TerminalTagLabel → TerminalTagCode
  | .direction => terminalTagRead <| branch (fun r => r.1 == some terminalTagTally)
      (terminalTagGoto (.terminal true)) (terminalTagGoto (.terminal false))
  | .terminal outward => (terminalTagMove outward false).code
  | .layer outward => terminalTagCheckLayer (steinerForestTerminalTagLayer outward) <|
      push 0 (fun _ => none) <| push 0 (fun _ => none) (terminalTagGoto (.restore outward))
  | .restore outward => (terminalTagMove outward true).code
  | .leaf state => StackIndexEmbedding.statement terminalTagSlots
      (terminalTagLeafTag.returningStatement .finish (TerminalTagLeaf.m state))
  | .finish => load (fun _ => terminalTagInitial) halt
  | .reject => terminalTagDrain.code

/-- Check the exact terminal layer, then use the height-zero native leaf test on the other fields. -/
abbrev steinerUnaryForestTerminalTagMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := TerminalTagSymbol
  Λ := TerminalTagLabel
  σ := TerminalTagRegister
  m := terminalTagProgram
  main := .direction
  initialState := terminalTagInitial

private def terminalTagTapes (raw terminal output : List TerminalTagSymbol) : TerminalTagTapes :=
  ![raw,terminal,[],[],output]

private def terminalTagCfg (state : Option TerminalTagLabel) (raw terminal output : List TerminalTagSymbol) :
    steinerUnaryForestTerminalTagMachine.Cfg :=
  ⟨state,terminalTagInitial,terminalTagTapes raw terminal output⟩

private abbrev TerminalTagRun (a b : steinerUnaryForestTerminalTagMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestTerminalTagMachine.step a (some b) time

private def terminalTagOne {a b : steinerUnaryForestTerminalTagMachine.Cfg}
    (step : steinerUnaryForestTerminalTagMachine.step a = some b) : TerminalTagRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def terminalTagThen {a b c : steinerUnaryForestTerminalTagMachine.Cfg} {x y : ℕ}
    (first : TerminalTagRun a b x) (next : TerminalTagRun b c y) : TerminalTagRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def terminalTagWithin {a b : steinerUnaryForestTerminalTagMachine.Cfg} {x y : ℕ}
    (run : TerminalTagRun a b x) (fits : x ≤ y) : TerminalTagRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem terminalTagCfg_ext {a b : steinerUnaryForestTerminalTagMachine.Cfg}
    (state : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem terminalTagStartStep (outward : Bool) (tail : List TerminalTagSymbol) :
    steinerUnaryForestTerminalTagMachine.step (terminalTagCfg (some .direction) (some outward::tail) [] []) =
      some (terminalTagCfg (some (.terminal outward)) tail [] []) := by
  cases outward <;> apply congrArg some <;> apply terminalTagCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private def terminalTagPrepare (outward : Bool) (terminal : ℕ) (tail : List TerminalTagSymbol) :
    TerminalTagRun (terminalTagCfg (some .direction) (some outward::(terminalTagUnary terminal++none::tail)) [] [])
      (terminalTagCfg (some (.layer outward)) tail (terminalTagUnary terminal) []) (terminal+2) := by
  let U := terminalTagUnary terminal
  let before := terminalTagTapes (U++none::tail) [] []
  let after := terminalTagTapes tail U []
  let move := terminalTagMove outward false
  have start := terminalTagOne (terminalTagStartStep outward (U++none::tail))
  have read := move.runUnary (host := terminalTagProgram) rfl terminalTagTally terminal (none::tail) before rfl rfl rfl
  have retained : move.afterTapes (List.replicate terminal terminalTagTally) (none::tail) before = after := by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate
  rw [retained] at read
  exact terminalTagWithin (terminalTagThen start read) (by omega)

private theorem terminalTagLayerStep (outward : Bool) (actual : ℕ) (body terminal : List TerminalTagSymbol) :
    let expected := steinerForestTerminalTagLayer outward
    let raw := terminalTagUnary actual++none::body
    steinerUnaryForestTerminalTagMachine.step (terminalTagCfg (some (.layer outward)) raw terminal []) =
      some (terminalTagCfg (some (if actual = expected then .restore outward else .reject))
        (if actual = expected then none::none::body else raw.drop (min actual expected+1)) terminal []) := by
  rcases actual with _ | _ | _ | actual <;> cases outward <;>
    apply congrArg some <;> apply terminalTagCfg_ext <;>
      first | rfl | (intro i; fin_cases i <;> rfl)

private def terminalTagBody (fields : SteinerForestRankFields) : List TerminalTagSymbol :=
  (encodeSteinerUnaryForestVertexFields {fields with layer := 0}).tail

private theorem terminalTagVertexWord (fields : SteinerForestRankFields) :
    encodeSteinerUnaryForestVertexFields fields =
      terminalTagUnary fields.layer++none::terminalTagBody fields := by
  rcases fields with ⟨layer,root,outward,history⟩
  let tail := terminalTagUnary root++none::(terminalTagUnary (if outward then 1 else 0)++[none])
  let labels := encodeSteinerUnaryHistoryLabels history
  change (terminalTagUnary layer++none::tail)++labels =
    terminalTagUnary layer++none::((none::tail)++labels).tail
  simp only [List.append_assoc,List.cons_append,List.tail_cons]

private theorem terminalTagNormalizedWord (input : SteinerForestTerminalTagInput) :
    encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input) =
      some input.outward::none::(terminalTagUnary input.terminal++none::none::terminalTagBody input.candidate) := by
  rcases input with ⟨outward,terminal,⟨layer,root,side,history⟩⟩
  rfl

private def terminalTagRestoreRun (input : SteinerForestTerminalTagInput) :
    let body := terminalTagBody input.candidate
    let word := encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input)
    TerminalTagRun (terminalTagCfg (some (.restore input.outward)) (none::none::body) (terminalTagUnary input.terminal) [])
      (terminalTagCfg (some (.leaf TerminalTagLeaf.main)) word [] []) (input.terminal+1) := by
  let body := terminalTagBody input.candidate
  let U := terminalTagUnary input.terminal
  let first := terminalTagTapes (none::none::body) U []
  let last := terminalTagTapes (encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input)) [] []
  let move := terminalTagMove input.outward true
  have run := move.runAll (host := terminalTagProgram) rfl U first rfl rfl
  have tapes : move.afterTapes U [] first = last := by
    funext i
    fin_cases i <;> first
    | rfl
    | change some input.outward::none::(U.reverse++none::none::body) = _
      rw [show U.reverse = U from List.reverse_replicate]
      exact (terminalTagNormalizedWord input).symm
  have length : U.length = input.terminal := List.length_replicate
  rw [tapes,length] at run
  exact run

private noncomputable def terminalTagRejectRun (raw terminal : List TerminalTagSymbol) :
    TerminalTagRun (terminalTagCfg (some .reject) raw terminal []) (terminalTagCfg none [] [] [terminalTagMark])
      (raw.length+terminal.length+1) := by
  let before := terminalTagTapes raw terminal []
  have run := terminalTagDrain.run (host := terminalTagProgram) rfl before
  have size : StackTapeDrain.mass before = raw.length+terminal.length := by
    simp only [before,StackTapeDrain.mass,Fin.sum_univ_succ,Fin.sum_univ_zero,terminalTagTapes,
      Matrix.cons_val_zero,Matrix.cons_val_succ,List.length_nil]
    omega
  have after : (⟨none,terminalTagInitial,Function.update (fun _ : Fin 5 => ([] : List TerminalTagSymbol))
      4 [terminalTagMark]⟩ : steinerUnaryForestTerminalTagMachine.Cfg) = terminalTagCfg none [] [] [terminalTagMark] := by
    apply terminalTagCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  change EvalsToInTime steinerUnaryForestTerminalTagMachine.step _ (some (⟨none,terminalTagInitial,
    Function.update (fun _ : Fin 5 => []) 4 [terminalTagMark]⟩ : steinerUnaryForestTerminalTagMachine.Cfg)) _ at run
  rw [size,after] at run
  exact run

private noncomputable def terminalTagLeafRun (input : SteinerForestTerminalTagInput) :
    let word := encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input)
    let answer := steinerUnaryForestLeafAnswer (terminalTagAsLeaf input)
    TerminalTagRun (terminalTagCfg (some (.leaf TerminalTagLeaf.main)) word [] [])
      (terminalTagCfg (some .finish) [] [] answer) (6*word.length+20) := by
  let word := encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input)
  let answer := steinerUnaryForestLeafAnswer (terminalTagAsLeaf input)
  let empty : TerminalTagTapes := fun _ => []
  have vacant (port : Fin 5) : empty (terminalTagSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalTagSlots terminalTagLeafTag .finish empty vacant rfl
    (initList TerminalTagLeaf word) 0 word (.leaf TerminalTagLeaf.main) terminalTagInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalTagSlots terminalTagLeafTag .finish empty vacant rfl
    (haltList TerminalTagLeaf answer) 4 answer .finish terminalTagInitial rfl rfl (fun _ => rfl)
  have sub : TM2OutputsInTime TerminalTagLeaf word (some answer) (6*word.length+20) :=
    steinerUnaryForestLeafMachine_run (terminalTagAsLeaf input)
  have native := StackIndexEmbedding.mountedReturn_run terminalTagSlots terminalTagLeafTag .finish empty
    (base := TerminalTagLeaf.m) (host := terminalTagProgram) (fun _ => rfl) sub
  rw [first,last] at native
  have start : Function.update empty (terminalTagSlots 0) word = terminalTagTapes word [] [] := by
    funext slot
    fin_cases slot <;> rfl
  have finish : Function.update empty (terminalTagSlots 4) answer = terminalTagTapes [] [] answer := by
    funext slot
    fin_cases slot <;> rfl
  rw [start,finish] at native
  exact native

private def terminalTagFinish (answer : List TerminalTagSymbol) :
    TerminalTagRun (terminalTagCfg (some .finish) [] [] answer) (terminalTagCfg none [] [] answer) 1 :=
  terminalTagOne rfl

private theorem terminalTagInit (word : List TerminalTagSymbol) :
    initList steinerUnaryForestTerminalTagMachine word = terminalTagCfg (some .direction) word [] [] := by
  apply terminalTagCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalTagDone (answer : List TerminalTagSymbol) :
    haltList steinerUnaryForestTerminalTagMachine answer = terminalTagCfg none [] [] answer := by
  apply terminalTagCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

/-- The single native computation checks the designated terminal tag in linear time. -/
noncomputable def steinerUnaryForestTerminalTagMachine_run (input : SteinerForestTerminalTagInput) :
    let word := encodeSteinerUnaryForestTerminalTag input
    TM2OutputsInTime steinerUnaryForestTerminalTagMachine word (some (steinerUnaryForestTerminalTagAnswer input))
      (8*word.length+26) := by
  let word := encodeSteinerUnaryForestTerminalTag input
  let W := encodeSteinerUnaryForestVertexFields input.candidate
  let U := terminalTagUnary input.terminal
  let body := terminalTagBody input.candidate
  let expected := steinerForestTerminalTagLayer input.outward
  let actual := input.candidate.layer
  let leafWord := encodeSteinerUnaryForestLeaf (terminalTagAsLeaf input)
  have shape : W = terminalTagUnary actual++none::body := terminalTagVertexWord input.candidate
  have wholeSize : word.length = input.terminal+W.length+2 := by
    change (some input.outward::(U++none::W)).length = _
    simp only [U,terminalTagUnary,List.length_cons,List.length_append,List.length_replicate]
    omega
  have vertexSize : W.length = actual+body.length+1 := by
    rw [shape]
    simp only [terminalTagUnary,List.length_append,List.length_cons,List.length_replicate]
    omega
  have next := terminalTagOne (terminalTagLayerStep input.outward actual body U)
  change TerminalTagRun (terminalTagCfg (some (.layer input.outward)) (terminalTagUnary actual++none::body) U [])
    (terminalTagCfg (some (if actual = expected then .restore input.outward else .reject))
      (if actual = expected then none::none::body else (terminalTagUnary actual++none::body).drop (min actual expected+1)) U [])
    1 at next
  rw [← shape] at next
  have start := terminalTagPrepare input.outward input.terminal W
  change TerminalTagRun (initList _ word) (haltList _ _) (8*word.length+26)
  rw [terminalTagInit,terminalTagDone]
  by_cases layer : actual = expected
  · simp only [ite_eq_left layer] at next
    have restore := terminalTagRestoreRun input
    have check := terminalTagLeafRun input
    have finish := terminalTagFinish (steinerUnaryForestLeafAnswer (terminalTagAsLeaf input))
    have same : steinerUnaryForestTerminalTagAnswer input = steinerUnaryForestLeafAnswer (terminalTagAsLeaf input) := by
      simp only [steinerUnaryForestTerminalTagAnswer,steinerUnaryForestLeafAnswer,terminalTagTest_of_layer input layer]
    rw [same]
    have checked := terminalTagThen (terminalTagThen (terminalTagThen (terminalTagThen start next) restore) check) finish
    have leafSize : leafWord.length = input.terminal+body.length+4 := by
      rw [show leafWord = _ from terminalTagNormalizedWord input]
      change (some input.outward::none::(U++none::none::body)).length = _
      simp only [U,terminalTagUnary,List.length_cons,List.length_append,List.length_replicate]
      omega
    have positive : 1 ≤ expected := by
      change 1 ≤ (if input.outward then 2 else 1)
      cases input.outward <;> decide
    apply terminalTagWithin checked
    change input.terminal+2+1+(input.terminal+1)+(6*leafWord.length+20)+1 ≤ 8*word.length+26
    omega
  · simp only [ite_eq_right layer] at next
    let rest := W.drop (min actual expected+1)
    have retained : rest.length ≤ W.length := by
      change (W.drop (min actual expected+1)).length ≤ W.length
      rw [List.length_drop]
      omega
    have clear := terminalTagRejectRun rest U
    have notTag : input.candidate ≠ ⟨expected,input.terminal,input.outward,[]⟩ := fun same =>
      layer (congrArg SteinerForestRankFields.layer same)
    have absent : steinerUnaryForestTerminalTagAnswer input = [terminalTagMark] := by
      change [some (decide (input.candidate = ⟨expected,input.terminal,input.outward,[]⟩))] = _
      simp only [notTag,decide_false,terminalTagMark]
    rw [absent]
    apply terminalTagWithin (terminalTagThen (terminalTagThen start next) clear)
    have ticks : U.length = input.terminal := List.length_replicate
    rw [ticks]
    change input.terminal+2+1+(rest.length+input.terminal+1) ≤ 8*word.length+26
    omega

/-- The exact source and sink tag test has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestTerminalTagMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestTerminalTag id steinerUnaryForestTerminalTagAnswer where
  tm := steinerUnaryForestTerminalTagMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*Polynomial.X+Polynomial.C 26
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryForestTerminalTagMachine_run input

end OnlineReachabilityPreservers
