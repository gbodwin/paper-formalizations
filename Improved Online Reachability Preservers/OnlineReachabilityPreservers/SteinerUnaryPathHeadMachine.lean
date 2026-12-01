import OnlineReachabilityPreservers.SteinerUnaryScoredPathMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Read the first arc from the native shortest-path answer. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PathHeadSymbol := SteinerGraphSeedStartSymbol
private abbrev PathHeadWord := List PathHeadSymbol
private abbrev PathHeadRegister := Option PathHeadSymbol
private instance : DecidableEq PathHeadSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PathHeadSymbol := steinerUnaryScoredPathMachine.Γk₀Fin
private def pathHeadEnd : PathHeadSymbol := steinerGraphSeedWordSymbol none
private def pathHeadTally : PathHeadSymbol := steinerGraphSeedWordSymbol (some true)
private def pathHeadKey (rank : ℕ) : PathHeadWord := List.replicate rank pathHeadTally++[pathHeadEnd]

private inductive PathHeadLabel where
  | start | inspect | capture (second : Bool) | emit
  deriving Fintype

private abbrev PathHeadCode := StackMachineTag.Program (Fin 3) PathHeadSymbol PathHeadLabel PathHeadRegister
private def pathHeadCapture (second : Bool) : StackPrefixMove (Fin 3) PathHeadSymbol PathHeadLabel PathHeadRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some pathHeadEnd
  insert := [pathHeadEnd]
  again := .capture second
  after := some (if second then .emit else .capture true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def pathHeadEmit : StackPrefixMove (Fin 3) PathHeadSymbol PathHeadLabel PathHeadRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def pathHeadProgram : PathHeadLabel → PathHeadCode
  | .start => pop 0 (fun _ seen => seen) <| branch Option.isSome
      (load (fun _ => none) <| goto fun _ => .inspect) halt
  | .inspect => peek 0 (fun _ seen => seen) <| branch Option.isSome
      (load (fun _ => none) <| goto fun _ => .capture false) halt
  | .capture second => (pathHeadCapture second).code
  | .emit => pathHeadEmit.code

/-- Consume the success marker and emit the first complete row, if present. -/
abbrev steinerUnaryPathHeadMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := PathHeadSymbol
  Λ := PathHeadLabel
  σ := PathHeadRegister
  main := .start
  initialState := none
  m := pathHeadProgram

private abbrev PathHeadHost := steinerUnaryPathHeadMachine
private abbrev PathHeadTapes := Fin 3 → PathHeadWord
private def pathHeadTapes (input scratch output : PathHeadWord) : PathHeadTapes :=
  fun port => if port=0 then input else if port=1 then scratch else output
private def pathHeadCfg (label : Option PathHeadLabel) (input scratch output : PathHeadWord) : PathHeadHost.Cfg :=
  ⟨label,none,pathHeadTapes input scratch output⟩
private abbrev PathHeadRun (first last : PathHeadHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PathHeadHost.step first (some last) ticks

/-- The unopened path tail stays on the input tape and the first row goes to tape two. -/
def steinerUnaryPathHeadHalted (tail answer : PathHeadWord) : steinerUnaryPathHeadMachine.Cfg :=
  pathHeadCfg none tail [] answer

/-- The original unary row encoding shared by path answers and cut rows. -/
def encodeSteinerUnaryPathHeadRows (rows : List (ℕ × ℕ)) : PathHeadWord :=
  (encodeSteinerUnaryArcRows rows).map steinerGraphSeedWordSymbol

private theorem pathHeadRows_cons (edge : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    encodeSteinerUnaryPathHeadRows (edge::rest) =
      pathHeadKey edge.1++(pathHeadKey edge.2++encodeSteinerUnaryPathHeadRows rest) := by
  rcases edge with ⟨left,right⟩
  simp only [encodeSteinerUnaryPathHeadRows,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,
    List.map_cons,pathHeadKey,pathHeadEnd,pathHeadTally,List.append_assoc,List.cons_append,List.nil_append]

private theorem pathHeadSetInput (input scratch output word : PathHeadWord) :
    Function.update (pathHeadTapes input scratch output) 0 word = pathHeadTapes word scratch output := by
  funext port
  fin_cases port <;> rfl

private theorem pathHeadSetScratch (input scratch output word : PathHeadWord) :
    Function.update (pathHeadTapes input scratch output) 1 word = pathHeadTapes input word output := by
  funext port
  fin_cases port <;> rfl

private theorem pathHeadSetOutput (input scratch output word : PathHeadWord) :
    Function.update (pathHeadTapes input scratch output) 2 word = pathHeadTapes input scratch word := by
  funext port
  fin_cases port <;> rfl

private def pathHeadThen {first middle last : PathHeadHost.Cfg} {x y : ℕ}
    (before : PathHeadRun first middle x) (after : PathHeadRun middle last y) : PathHeadRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem pathHeadInitList (input : PathHeadWord) :
    initList PathHeadHost input = pathHeadCfg (some .start) input [] [] := by
  apply congrArg (fun tapes : PathHeadTapes => (⟨some .start,none,tapes⟩ : PathHeadHost.Cfg))
  funext port
  fin_cases port <;> rfl

private def pathHeadOne {first last : PathHeadHost.Cfg} (step : PathHeadHost.step first = some last) :
    PathHeadRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def pathHeadMarker (rest : PathHeadWord) :
    PathHeadRun (initList PathHeadHost (.inl ()::rest)) (pathHeadCfg (some .inspect) rest [] []) 1 := by
  rw [pathHeadInitList]
  apply pathHeadOne
  change some (⟨some .inspect,none,Function.update (pathHeadTapes (.inl ()::rest) [] []) 0 rest⟩ : PathHeadHost.Cfg) = _
  rw [pathHeadSetInput]
  rfl

private def pathHeadAbsent : PathHeadRun (initList PathHeadHost []) (steinerUnaryPathHeadHalted [] []) 1 := by
  rw [pathHeadInitList]
  apply pathHeadOne
  change some (⟨none,none,Function.update (pathHeadTapes [] [] []) 0 []⟩ : PathHeadHost.Cfg) = _
  rw [pathHeadSetInput]
  rfl

private def pathHeadCaptureRun (second : Bool) (rank : ℕ) (suffix scratch : PathHeadWord) :
    PathHeadRun (pathHeadCfg (some (.capture second)) (pathHeadKey rank++suffix) scratch [])
      (pathHeadCfg (pathHeadCapture second).after suffix ((pathHeadKey rank).reverse++scratch) []) (rank+1) := by
  let tapes := pathHeadTapes (pathHeadKey rank++suffix) scratch []
  let move := pathHeadCapture second
  have source : tapes move.source = List.replicate rank pathHeadTally++pathHeadEnd::suffix := by
    simp only [tapes,move,pathHeadCapture,pathHeadTapes,ite_true,pathHeadKey,List.append_assoc,List.singleton_append]
  have captured := move.runUnary (host := pathHeadProgram) rfl pathHeadTally rank (pathHeadEnd::suffix) tapes source rfl rfl
  change PathHeadRun (pathHeadCfg (some (.capture second)) (pathHeadKey rank++suffix) scratch [])
    ⟨move.after,none,Function.update (Function.update tapes 1 ([pathHeadEnd]++
      (List.replicate rank pathHeadTally).reverse++scratch)) 0 suffix⟩ (rank+1) at captured
  simp only [tapes,pathHeadSetScratch,pathHeadSetInput] at captured
  simpa only [pathHeadCfg,pathHeadKey,List.reverse_append,List.reverse_singleton] using captured

private def pathHeadEmitRun (input reversed : PathHeadWord) :
    PathHeadRun (pathHeadCfg (some .emit) input reversed [])
      (steinerUnaryPathHeadHalted input reversed.reverse) (reversed.length+1) := by
  let tapes := pathHeadTapes input reversed []
  have emit := pathHeadEmit.runAll (host := pathHeadProgram) rfl reversed tapes rfl rfl
  change PathHeadRun (pathHeadCfg (some .emit) input reversed [])
    ⟨none,none,Function.update (Function.update tapes 2 (reversed.reverse++[])) 1 []⟩ (reversed.length+1) at emit
  simpa only [tapes,pathHeadSetOutput,pathHeadSetScratch,List.append_nil,steinerUnaryPathHeadHalted,pathHeadCfg] using emit

private def pathHeadRowRun (edge : ℕ × ℕ) (tail : List (ℕ × ℕ)) :
    let body := encodeSteinerUnaryPathHeadRows (edge::tail)
    let answer := encodeSteinerUnaryPathHeadRows [edge]
    let remainder := encodeSteinerUnaryPathHeadRows tail
    PathHeadRun (initList PathHeadHost (.inl ()::body))
      (steinerUnaryPathHeadHalted remainder answer) (2*answer.length+3) := by
  intro body answer remainder
  let left := pathHeadKey edge.1
  let right := pathHeadKey edge.2
  have entered := pathHeadMarker body
  have bodyShape : body = left++(right++remainder) := pathHeadRows_cons edge tail
  have inspect : PathHeadRun (pathHeadCfg (some .inspect) body [] []) (pathHeadCfg (some (.capture false)) body [] []) 1 := by
    rw [bodyShape]
    change PathHeadRun (pathHeadCfg (some .inspect) ((List.replicate edge.1 pathHeadTally++[pathHeadEnd])++
      (right++remainder)) [] []) (pathHeadCfg (some (.capture false)) ((List.replicate edge.1 pathHeadTally++
      [pathHeadEnd])++(right++remainder)) [] []) 1
    generalize edge.1 = k
    cases k <;> exact pathHeadOne rfl
  have a := pathHeadCaptureRun false edge.1 (right++remainder) []
  have b := pathHeadCaptureRun true edge.2 remainder left.reverse
  simp only [List.append_nil] at a
  have answerShape : answer = left++right := by
    simpa only [show encodeSteinerUnaryPathHeadRows [] = [] from rfl,List.append_nil] using pathHeadRows_cons edge []
  have got : right.reverse++left.reverse = answer.reverse := by
    rw [answerShape,List.reverse_append]
  change PathHeadRun (pathHeadCfg (some (.capture false)) (left++(right++remainder)) [] [])
    (pathHeadCfg (some (.capture true)) (right++remainder) left.reverse []) (edge.1+1) at a
  change PathHeadRun (pathHeadCfg (some (.capture true)) (right++remainder) left.reverse [])
    (pathHeadCfg (some .emit) remainder (right.reverse++left.reverse) []) (edge.2+1) at b
  rw [← bodyShape] at a
  rw [got] at b
  have emitted := pathHeadEmitRun remainder answer.reverse
  rw [List.reverse_reverse,List.length_reverse] at emitted
  have run := pathHeadThen (pathHeadThen (pathHeadThen (pathHeadThen entered inspect) a) b) emitted
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have width : answer.length = edge.1+1+(edge.2+1) := by
    simp only [answer,pathHeadRows_cons,pathHeadKey,show encodeSteinerUnaryPathHeadRows [] = [] from rfl,
      List.length_append,List.length_replicate,List.length_singleton,List.length_nil]
  omega

/-- A linear bound in the whole path word, with no scan of the remaining rows. -/
noncomputable def steinerUnaryPathHeadClock : Polynomial ℕ := Polynomial.C 2*Polynomial.X+Polynomial.C 1

/-- Read the first arc of the actual native path answer and leave every later row intact. -/
noncomputable def steinerUnaryPathHeadMachine_run (path : Option (List (ℕ × ℕ))) :
    let input := encodeSteinerUnaryScoredPathAnswer path
    let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
    let answer := encodeSteinerUnaryPathHeadRows (path.bind List.head?).toList
    PathHeadRun (initList PathHeadHost input) (steinerUnaryPathHeadHalted tail answer)
      (steinerUnaryPathHeadClock.eval input.length) := by
  rcases path with _|path
  · refine ⟨pathHeadAbsent.toEvalsTo,pathHeadAbsent.steps_le_m.trans ?_⟩
    simp [steinerUnaryPathHeadClock,encodeSteinerUnaryScoredPathAnswer]
  rcases path with _|⟨edge,tail⟩
  · have first := pathHeadMarker []
    have diagonal : PathHeadRun (pathHeadCfg (some .inspect) [] [] []) (steinerUnaryPathHeadHalted [] []) 1 :=
      ⟨⟨1,rfl⟩,le_rfl⟩
    have run := pathHeadThen first diagonal
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by norm_num [steinerUnaryPathHeadClock,encodeSteinerUnaryScoredPathAnswer,
      encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues])⟩
  · let answer := encodeSteinerUnaryPathHeadRows [edge]
    let body := encodeSteinerUnaryPathHeadRows (edge::tail)
    have run := pathHeadRowRun edge tail
    have contains : answer.length ≤ body.length := by
      simp only [answer,body,pathHeadRows_cons,List.length_append,
        show encodeSteinerUnaryPathHeadRows [] = [] from rfl,List.length_nil]
      omega
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 2*answer.length+3 ≤ steinerUnaryPathHeadClock.eval (body.length+1)
    simp only [steinerUnaryPathHeadClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

end OnlineReachabilityPreservers
