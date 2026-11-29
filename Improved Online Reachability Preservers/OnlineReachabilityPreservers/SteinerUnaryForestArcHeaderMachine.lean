import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestVertexDecodeMachine

/-! Check the shared root and layer of two decoded forest vertices before inspecting their histories. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The three possible directed arc shapes at one copied root. -/
inductive SteinerForestArcKind
  | inward | outward | bridge
  deriving DecidableEq, Repr

instance : Fintype SteinerForestArcKind where
  elems := {.inward,.outward,.bridge}
  complete kind := by cases kind <;> decide

/-- A common root and the histories in the order required by the subsequent shape check. -/
structure SteinerForestArcHeader where
  kind : SteinerForestArcKind
  root : ℕ
  firstHistory : List ℕ
  secondHistory : List ℕ
  deriving DecidableEq, Repr

private def forestArcHeaderKind : Bool → Bool → Option SteinerForestArcKind
  | false,false => some .inward
  | true,true => some .outward
  | false,true => some .bridge
  | true,false => none

/-- Test copied layer zero, the common root, and the direction of the two vertices. -/
def steinerForestArcHeader (left right : SteinerForestRankFields) : Option SteinerForestArcHeader :=
  if left.layer = 0 ∧ right.layer = 0 ∧ left.root = right.root then
    (forestArcHeaderKind left.outward right.outward).map fun kind =>
      match kind with
      | .inward => ⟨kind,left.root,right.history,left.history⟩
      | _ => ⟨kind,left.root,left.history,right.history⟩
  else none

/-- A separator outside the unary alphabet divides the two decoded vertex records. -/
abbrev SteinerForestArcHeaderSymbol := Unit ⊕ Option Bool
private abbrev ArcHeaderSymbol := SteinerForestArcHeaderSymbol
private def arcHeaderBoundary : ArcHeaderSymbol := Sum.inl ()
private def arcHeaderEnd : ArcHeaderSymbol := Sum.inr none
private def arcHeaderTally : ArcHeaderSymbol := Sum.inr (some true)
private def arcHeaderUnary (n : ℕ) : List ArcHeaderSymbol := List.replicate n arcHeaderTally

private def arcHeaderKindMark : SteinerForestArcKind → ArcHeaderSymbol
  | .inward => Sum.inr (some false)
  | .outward => Sum.inr (some true)
  | .bridge => Sum.inr none

/-- The input is the exact native vertex format with one outer separator. -/
def encodeSteinerUnaryForestArcHeader (pair : SteinerForestRankFields × SteinerForestRankFields) :
    List SteinerForestArcHeaderSymbol :=
  (encodeSteinerUnaryForestVertexFields pair.1).map Sum.inr ++
    arcHeaderBoundary :: (encodeSteinerUnaryForestVertexFields pair.2).map Sum.inr

/-- An accepted header retains one root and both histories, in the order specified by its kind. -/
def encodeSteinerUnaryForestArcHeaderAnswer (answer : Option SteinerForestArcHeader) : List SteinerForestArcHeaderSymbol :=
  match answer with
  | none => [arcHeaderBoundary]
  | some fields =>
    arcHeaderKindMark fields.kind :: (arcHeaderUnary fields.root ++ arcHeaderEnd ::
      ((encodeSteinerUnaryHistoryLabels fields.firstHistory).map Sum.inr ++
        arcHeaderBoundary :: (encodeSteinerUnaryHistoryLabels fields.secondHistory).map Sum.inr))

/-- Return the exact framed header for the decoded pair. -/
def steinerUnaryForestArcHeaderAnswer (pair : SteinerForestRankFields × SteinerForestRankFields) :
    List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestArcHeaderAnswer (steinerForestArcHeader pair.1 pair.2)

private inductive ArcHeaderLabel where
  | leftLayer | leftRoot | leftSide | leftHistory (outward : Bool)
  | rightLayer (leftOutward : Bool) | rightRoot (leftOutward : Bool) | rightSide (leftOutward : Bool)
  | rightHistory (kind : SteinerForestArcKind) | compareRoots (kind : SteinerForestArcKind)
  | emitSecond (kind : SteinerForestArcKind) | emitFirst (kind : SteinerForestArcKind)
  | emitRoot (kind : SteinerForestArcKind) | reject
  deriving Fintype

private abbrev ArcHeaderRegister := Option ArcHeaderSymbol × Option ArcHeaderSymbol
private abbrev ArcHeaderCode := StackMachineTag.Program (Fin 7) ArcHeaderSymbol ArcHeaderLabel ArcHeaderRegister
private abbrev ArcHeaderTapes := Fin 7 → List ArcHeaderSymbol

private def arcHeaderInitial : ArcHeaderRegister := (none,none)
private def arcHeaderGoto (label : ArcHeaderLabel) : ArcHeaderCode :=
  load (fun _ => arcHeaderInitial) (goto fun _ => label)
private def arcHeaderRead (slot : Fin 7) (rest : ArcHeaderCode) : ArcHeaderCode :=
  pop slot (fun _ seen => (seen,none)) rest
private def arcHeaderRejectDone : ArcHeaderCode :=
  push 6 (fun _ => arcHeaderBoundary) (load (fun _ => arcHeaderInitial) halt)

private def arcHeaderDrain : List (Fin 7) → ArcHeaderCode
  | [] => arcHeaderRejectDone
  | slot::rest => arcHeaderRead slot (branch (fun r => r.1.isSome) (arcHeaderGoto .reject) (arcHeaderDrain rest))

private def arcHeaderLayer (next : ArcHeaderLabel) : ArcHeaderCode :=
  arcHeaderRead 0 <| branch (fun r => r.1 == some arcHeaderEnd) (arcHeaderGoto next) (arcHeaderGoto .reject)

private def arcHeaderSide (next : Bool → ArcHeaderLabel) : ArcHeaderCode :=
  arcHeaderRead 0 <| branch (fun r => r.1 == some arcHeaderEnd)
    (arcHeaderGoto (next false)) (arcHeaderRead 0 (arcHeaderGoto (next true)))

private def arcHeaderAfterRightSide (left right : Bool) : ArcHeaderLabel :=
  match forestArcHeaderKind left right with
  | none => .reject
  | some kind => .rightHistory kind

private inductive ArcHeaderMove where
  | leftRoot | leftHistory (outward : Bool) | rightRoot (leftOutward : Bool) | rightHistory (kind : SteinerForestArcKind)
  | second (kind : SteinerForestArcKind) | first (kind : SteinerForestArcKind) | root (kind : SteinerForestArcKind)

private def arcHeaderSource : ArcHeaderMove → Fin 7
  | .leftRoot | .leftHistory _ | .rightRoot _ | .rightHistory _ => 0
  | .first .inward | .second .outward | .second .bridge => 5
  | .second .inward | .first .outward | .first .bridge => 4
  | .root _ => 3

private def arcHeaderDest : ArcHeaderMove → Fin 7
  | .leftRoot => 1
  | .rightRoot _ => 2
  | .leftHistory _ => 4
  | .rightHistory _ => 5
  | .second _ | .first _ | .root _ => 6

private def arcHeaderStop : ArcHeaderMove → Option ArcHeaderSymbol
  | .leftRoot | .rightRoot _ => some arcHeaderEnd
  | .leftHistory _ => some arcHeaderBoundary
  | _ => none

private def arcHeaderInsert : ArcHeaderMove → List ArcHeaderSymbol
  | .second _ => [arcHeaderBoundary]
  | .first _ => [arcHeaderEnd]
  | .root kind => [arcHeaderKindMark kind]
  | _ => []

private def arcHeaderFrom : ArcHeaderMove → ArcHeaderLabel
  | .leftRoot => .leftRoot
  | .leftHistory outward => .leftHistory outward
  | .rightRoot leftOutward => .rightRoot leftOutward
  | .rightHistory kind => .rightHistory kind
  | .second kind => .emitSecond kind
  | .first kind => .emitFirst kind
  | .root kind => .emitRoot kind

private def arcHeaderAfter : ArcHeaderMove → Option ArcHeaderLabel
  | .leftRoot => some .leftSide
  | .leftHistory outward => some (.rightLayer outward)
  | .rightRoot leftOutward => some (.rightSide leftOutward)
  | .rightHistory kind => some (.compareRoots kind)
  | .second kind => some (.emitFirst kind)
  | .first kind => some (.emitRoot kind)
  | .root _ => none

private def arcHeaderMove (mode : ArcHeaderMove) :
    StackPrefixMove (Fin 7) ArcHeaderSymbol ArcHeaderLabel ArcHeaderRegister where
  source := arcHeaderSource mode
  destination := arcHeaderDest mode
  apart := by
    cases mode with
    | leftHistory outward | rightRoot outward => cases outward <;> decide
    | rightHistory kind | second kind | first kind | root kind => cases kind <;> decide
    | leftRoot => decide
  delimiter := arcHeaderStop mode
  insert := arcHeaderInsert mode
  again := arcHeaderFrom mode
  after := arcHeaderAfter mode
  initial := arcHeaderInitial
  record value := (value,none)
  read := Prod.fst
  read_record _ := rfl

private def arcHeaderProgram : ArcHeaderLabel → ArcHeaderCode
  | .leftLayer => arcHeaderLayer .leftRoot
  | .leftRoot => (arcHeaderMove .leftRoot).code
  | .leftSide => arcHeaderSide .leftHistory
  | .leftHistory outward => (arcHeaderMove (.leftHistory outward)).code
  | .rightLayer leftOutward => arcHeaderLayer (.rightRoot leftOutward)
  | .rightRoot leftOutward => (arcHeaderMove (.rightRoot leftOutward)).code
  | .rightSide leftOutward => arcHeaderSide (arcHeaderAfterRightSide leftOutward)
  | .rightHistory kind => (arcHeaderMove (.rightHistory kind)).code
  | .compareRoots kind =>
    arcHeaderRead 1 <| pop 2 (fun r seen => (r.1,seen)) <|
      branch (fun r => r.1.isSome && r.2.isSome)
        (push 3 (fun _ => arcHeaderTally) (arcHeaderGoto (.compareRoots kind)))
        (branch (fun r => r.1.isNone && r.2.isNone) (arcHeaderGoto (.emitSecond kind)) (arcHeaderGoto .reject))
  | .emitSecond kind => (arcHeaderMove (.second kind)).code
  | .emitFirst kind => (arcHeaderMove (.first kind)).code
  | .emitRoot kind => (arcHeaderMove (.root kind)).code
  | .reject => arcHeaderDrain (List.finRange 7)

/-- Check the common layer, root and sides, and emit the two archived histories in canonical order. -/
abbrev steinerUnaryForestArcHeaderMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := ArcHeaderSymbol
  Λ := ArcHeaderLabel
  σ := ArcHeaderRegister
  m := arcHeaderProgram
  main := .leftLayer
  initialState := arcHeaderInitial

private def arcHeaderTapes (raw leftRoot rightRoot root left right answer : List ArcHeaderSymbol) : ArcHeaderTapes :=
  ![raw,leftRoot,rightRoot,root,left,right,answer]

private def arcHeaderCfg (label : Option ArcHeaderLabel) (raw leftRoot rightRoot root left right answer : List ArcHeaderSymbol) :
    steinerUnaryForestArcHeaderMachine.Cfg :=
  ⟨label,arcHeaderInitial,arcHeaderTapes raw leftRoot rightRoot root left right answer⟩

private abbrev ArcHeaderRun (a b : steinerUnaryForestArcHeaderMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestArcHeaderMachine.step a (some b) clock

private def arcHeaderOne {a b : steinerUnaryForestArcHeaderMachine.Cfg}
    (step : steinerUnaryForestArcHeaderMachine.step a = some b) : ArcHeaderRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def arcHeaderThen {a b c : steinerUnaryForestArcHeaderMachine.Cfg} {x y : ℕ}
    (first : ArcHeaderRun a b x) (next : ArcHeaderRun b c y) : ArcHeaderRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def arcHeaderWithin {a b : steinerUnaryForestArcHeaderMachine.Cfg} {x y : ℕ}
    (run : ArcHeaderRun a b x) (fits : x ≤ y) : ArcHeaderRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem arcHeaderCfg_eq {c : steinerUnaryForestArcHeaderMachine.Cfg} {state : Option ArcHeaderLabel}
    {raw leftRoot rightRoot root left right answer : List ArcHeaderSymbol}
    (label : c.l = state) (register : c.var = arcHeaderInitial)
    (s0 : c.stk 0 = raw) (s1 : c.stk 1 = leftRoot) (s2 : c.stk 2 = rightRoot)
    (s3 : c.stk 3 = root) (s4 : c.stk 4 = left) (s5 : c.stk 5 = right) (s6 : c.stk 6 = answer) :
    c = arcHeaderCfg state raw leftRoot rightRoot root left right answer := by
  rcases c with ⟨old,seen,tapes⟩
  cases label
  cases register
  apply congrArg (fun word => (⟨old,arcHeaderInitial,word⟩ : steinerUnaryForestArcHeaderMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | exact s5 | exact s6

private abbrev arcHeaderExecuted (label : ArcHeaderLabel)
    (raw leftRoot rightRoot root left right answer : List ArcHeaderSymbol) : steinerUnaryForestArcHeaderMachine.Cfg :=
  TM2.stepAux (arcHeaderProgram label) arcHeaderInitial (arcHeaderTapes raw leftRoot rightRoot root left right answer)

private theorem arcHeaderStep {label : ArcHeaderLabel} {state : Option ArcHeaderLabel}
    {raw leftRoot rightRoot root left right answer raw' leftRoot' rightRoot' root' left' right' answer' : List ArcHeaderSymbol}
    (next : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).l = state)
    (register : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).var = arcHeaderInitial)
    (s0 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 0 = raw')
    (s1 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 1 = leftRoot')
    (s2 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 2 = rightRoot')
    (s3 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 3 = root')
    (s4 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 4 = left')
    (s5 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 5 = right')
    (s6 : (arcHeaderExecuted label raw leftRoot rightRoot root left right answer).stk 6 = answer') :
    steinerUnaryForestArcHeaderMachine.step (arcHeaderCfg (some label) raw leftRoot rightRoot root left right answer) =
      some (arcHeaderCfg state raw' leftRoot' rightRoot' root' left' right' answer') :=
  congrArg some (arcHeaderCfg_eq next register s0 s1 s2 s3 s4 s5 s6)

private def arcHeaderLayerLabel (right : Option Bool) : ArcHeaderLabel :=
  right.elim .leftLayer .rightLayer
private def arcHeaderRootLabel (right : Option Bool) : ArcHeaderLabel :=
  right.elim .leftRoot .rightRoot
private def arcHeaderSideLabel (right : Option Bool) : ArcHeaderLabel :=
  right.elim .leftSide .rightSide
private def arcHeaderHistoryLabel (right : Option Bool) (outward : Bool) : ArcHeaderLabel :=
  right.elim (.leftHistory outward) (fun leftOutward => arcHeaderAfterRightSide leftOutward outward)

private def arcHeaderSideWord (outward : Bool) : List ArcHeaderSymbol :=
  if outward then [arcHeaderTally,arcHeaderEnd] else [arcHeaderEnd]

private theorem arcHeaderLayerStep (side : Option Bool) (layer : ℕ) (pending leftRoot left : List ArcHeaderSymbol) :
    let word := arcHeaderUnary layer++arcHeaderEnd::pending
    steinerUnaryForestArcHeaderMachine.step (arcHeaderCfg (some (arcHeaderLayerLabel side)) word leftRoot [] [] left [] []) =
      some (arcHeaderCfg (some (if layer = 0 then arcHeaderRootLabel side else .reject)) word.tail leftRoot [] [] left [] []) := by
  cases side <;> cases layer <;> apply arcHeaderStep <;> rfl

private theorem arcHeaderSideStep (side : Option Bool) (outward : Bool)
    (pending leftRoot rightRoot left : List ArcHeaderSymbol) :
    steinerUnaryForestArcHeaderMachine.step
      (arcHeaderCfg (some (arcHeaderSideLabel side)) (arcHeaderSideWord outward++pending) leftRoot rightRoot [] left [] []) =
      some (arcHeaderCfg (some (arcHeaderHistoryLabel side outward)) pending leftRoot rightRoot [] left [] []) := by
  cases side <;> cases outward <;> apply arcHeaderStep <;> rfl

private theorem arcHeaderCompareStep (kind : SteinerForestArcKind)
    (leftRoot rightRoot root left right : List ArcHeaderSymbol) :
    steinerUnaryForestArcHeaderMachine.step (arcHeaderCfg (some (.compareRoots kind)) [] leftRoot rightRoot root left right []) =
      some (arcHeaderCfg (some (if leftRoot.isEmpty && rightRoot.isEmpty then .emitSecond kind
          else if !leftRoot.isEmpty && !rightRoot.isEmpty then .compareRoots kind else .reject))
        [] leftRoot.tail rightRoot.tail
        (if !leftRoot.isEmpty && !rightRoot.isEmpty then arcHeaderTally::root else root) left right []) := by
  cases leftRoot <;> cases rightRoot <;> apply arcHeaderStep <;> rfl

private theorem arcHeaderMoveCode (mode : ArcHeaderMove) :
    arcHeaderProgram (arcHeaderMove mode).again = (arcHeaderMove mode).code := by cases mode <;> rfl

private def arcHeaderTransfer (mode : ArcHeaderMove) (word tail : List ArcHeaderSymbol)
    (tapes assembled : ArcHeaderTapes)
    (shape : tapes (arcHeaderSource mode) = word++tail)
    (allowed : ∀ value ∈ word, (arcHeaderMove mode).accept (some value) = true)
    (stop : (arcHeaderMove mode).accept tail.head? = false)
    (arrange : (arcHeaderMove mode).afterTapes word tail tapes = assembled) :
    ArcHeaderRun ⟨some (arcHeaderFrom mode),arcHeaderInitial,tapes⟩ ⟨arcHeaderAfter mode,arcHeaderInitial,assembled⟩ (word.length+1) := by
  have run := (arcHeaderMove mode).run (arcHeaderMoveCode mode) word tail tapes shape allowed stop
  rw [arrange] at run
  exact run

private def arcHeaderTransferAll (mode : ArcHeaderMove) (word : List ArcHeaderSymbol)
    (tapes assembled : ArcHeaderTapes)
    (shape : tapes (arcHeaderSource mode) = word) (accept : (arcHeaderMove mode).delimiter = none)
    (arrange : (arcHeaderMove mode).afterTapes word [] tapes = assembled) :
    ArcHeaderRun ⟨some (arcHeaderFrom mode),arcHeaderInitial,tapes⟩ ⟨arcHeaderAfter mode,arcHeaderInitial,assembled⟩ (word.length+1) := by
  have run := (arcHeaderMove mode).runAll (arcHeaderMoveCode mode) word tapes shape accept
  rw [arrange] at run
  exact run

private theorem arcHeaderFrame (fields : SteinerForestRankFields) :
    (encodeSteinerUnaryForestVertexFields fields).map Sum.inr =
      arcHeaderUnary fields.layer++arcHeaderEnd::(arcHeaderUnary fields.root++arcHeaderEnd::
        (arcHeaderSideWord fields.outward ++ (encodeSteinerUnaryHistoryLabels fields.history).map Sum.inr)) := by
  change ((List.replicate fields.layer (some true) ++ none ::
      (List.replicate fields.root (some true) ++ none ::
        (List.replicate (if fields.outward then 1 else 0) (some true) ++ [none]))) ++
      encodeSteinerUnaryHistoryLabels fields.history).map Sum.inr = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append,
    arcHeaderUnary,arcHeaderEnd,arcHeaderTally,arcHeaderSideWord]
  cases fields.outward <;> rfl

private def arcHeaderNonemptySlot (tapes : ArcHeaderTapes) (ports : List (Fin 7)) : Option (Fin 7) :=
  ports.find? (fun slot => !(tapes slot).isEmpty)

private def arcHeaderMass (tapes : ArcHeaderTapes) : ℕ :=
  ∑ slot : Fin 7, (tapes slot).length

private theorem arcHeaderDrainEval (ports : List (Fin 7)) (register : ArcHeaderRegister) (tapes : ArcHeaderTapes) :
    TM2.stepAux (arcHeaderDrain ports) register tapes =
      match arcHeaderNonemptySlot tapes ports with
      | none => ⟨none,arcHeaderInitial,Function.update tapes 6 (arcHeaderBoundary::tapes 6)⟩
      | some slot => ⟨some .reject,arcHeaderInitial,Function.update tapes slot (tapes slot).tail⟩ := by
  induction ports generalizing register tapes with
  | nil => rfl
  | cons slot ports ih =>
    cases word : tapes slot with
    | nil =>
      have retained : Function.update tapes slot [] = tapes :=
        (congrArg (Function.update tapes slot) word.symm).trans (Function.update_eq_self ..)
      simp only [arcHeaderDrain,arcHeaderRead,TM2.stepAux,word,List.head?_nil,List.tail_nil,retained,
        Option.isSome_none,Bool.cond_false,arcHeaderNonemptySlot,List.find?_cons,List.isEmpty_nil,Bool.not_true]
      exact ih _ _
    | cons mark rest =>
      simp only [arcHeaderDrain,arcHeaderRead,arcHeaderGoto,TM2.stepAux,word,List.head?_cons,List.tail_cons,
        Option.isSome_some,Bool.cond_true,arcHeaderNonemptySlot,List.find?_cons,List.isEmpty_cons,Bool.not_false]

private theorem arcHeaderMassPop (tapes : ArcHeaderTapes) (slot : Fin 7) (live : (tapes slot).isEmpty = false) :
    arcHeaderMass (Function.update tapes slot (tapes slot).tail)+1 = arcHeaderMass tapes := by
  let next := Function.update tapes slot (tapes slot).tail
  have after := Finset.sum_erase_add Finset.univ (fun i => (next i).length) (Finset.mem_univ slot)
  have before := Finset.sum_erase_add Finset.univ (fun i => (tapes i).length) (Finset.mem_univ slot)
  have other : ∑ i ∈ Finset.univ.erase slot, (next i).length =
      ∑ i ∈ Finset.univ.erase slot, (tapes i).length := by
    refine Finset.sum_congr rfl ?_
    intro i member
    rw [show next i = tapes i from Function.update_of_ne (Finset.ne_of_mem_erase member) _ _]
  have less : (tapes slot).tail.length+1 = (tapes slot).length := by
    cases word : tapes slot with
    | nil => simp [word] at live
    | cons _ _ => rfl
  have own : next slot = (tapes slot).tail := Function.update_self ..
  change (∑ i : Fin 7, (next i).length)+1 = ∑ i : Fin 7, (tapes i).length
  rw [← after,← before,other,own]
  omega

private noncomputable def arcHeaderRejectRun (tapes : ArcHeaderTapes) :
    ArcHeaderRun ⟨some .reject,arcHeaderInitial,tapes⟩ (arcHeaderCfg none [] [] [] [] [] [] [arcHeaderBoundary])
      (arcHeaderMass tapes+1) := by
  cases next : arcHeaderNonemptySlot tapes (List.finRange 7) with
  | none =>
    have empty (i : Fin 7) : tapes i = [] := by
      have nowhere := List.find?_eq_none.mp next i (List.mem_finRange i)
      simpa using nowhere
    have erase : tapes = arcHeaderTapes [] [] [] [] [] [] [] := by
      funext i
      fin_cases i <;> exact empty _
    have one : steinerUnaryForestArcHeaderMachine.step ⟨some .reject,arcHeaderInitial,tapes⟩ =
        some (arcHeaderCfg none [] [] [] [] [] [] [arcHeaderBoundary]) := by
      change some (TM2.stepAux (arcHeaderDrain (List.finRange 7)) arcHeaderInitial tapes) = _
      rw [arcHeaderDrainEval,next,erase]
      apply congrArg some
      apply arcHeaderCfg_eq <;> rfl
    exact arcHeaderWithin (arcHeaderOne one) (by omega)
  | some slot =>
    let later := Function.update tapes slot (tapes slot).tail
    have live : (tapes slot).isEmpty = false := by
      have present := List.find?_some next
      cases shape : (tapes slot).isEmpty <;> simp_all
    have delta := arcHeaderMassPop tapes slot live
    have one : steinerUnaryForestArcHeaderMachine.step ⟨some .reject,arcHeaderInitial,tapes⟩ =
        some ⟨some .reject,arcHeaderInitial,later⟩ := by
      change some (TM2.stepAux (arcHeaderDrain (List.finRange 7)) arcHeaderInitial tapes) = _
      rw [arcHeaderDrainEval,next]
      rfl
    have rest := arcHeaderRejectRun later
    have dec : arcHeaderMass later+1 = arcHeaderMass tapes := delta
    exact arcHeaderWithin (arcHeaderThen (arcHeaderOne one) rest) (by omega)
termination_by arcHeaderMass tapes
decreasing_by omega

private noncomputable def arcHeaderRejectLists (raw lroot rroot root left right answer : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some .reject) raw lroot rroot root left right answer)
      (arcHeaderCfg none [] [] [] [] [] [] [arcHeaderBoundary])
      (raw.length+lroot.length+rroot.length+root.length+left.length+right.length+answer.length+1) := by
  have run := arcHeaderRejectRun (arcHeaderTapes raw lroot rroot root left right answer)
  have length : arcHeaderMass (arcHeaderTapes raw lroot rroot root left right answer) =
      raw.length+lroot.length+rroot.length+root.length+left.length+right.length+answer.length := by
    simp only [arcHeaderMass,Fin.sum_univ_succ,Fin.sum_univ_zero,arcHeaderTapes,Matrix.cons_val_zero,Matrix.cons_val_succ]
    omega
  rw [length] at run
  exact run

private def arcHeaderRootMove (side : Option Bool) : ArcHeaderMove :=
  side.elim .leftRoot .rightRoot

private def arcHeaderReadRoot (side : Option Bool) (root : ℕ) (rest retainedLeft left : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (arcHeaderRootLabel side)) (arcHeaderUnary root++arcHeaderEnd::rest)
        retainedLeft [] [] left [] [])
      (arcHeaderCfg (some (arcHeaderSideLabel side)) rest
        (if side.isNone then arcHeaderUnary root++retainedLeft else retainedLeft)
        (if side.isSome then arcHeaderUnary root else []) [] left [] []) (root+1) := by
  let U := arcHeaderUnary root
  let before := arcHeaderTapes (U++arcHeaderEnd::rest) retainedLeft [] [] left [] []
  let after := arcHeaderTapes rest
    (if side.isNone then U++retainedLeft else retainedLeft) (if side.isSome then U else []) [] left [] []
  let mode := arcHeaderRootMove side
  have allowed (value : ArcHeaderSymbol) (present : value ∈ U) : (arcHeaderMove mode).accept (some value) = true := by
    obtain rfl := List.eq_of_mem_replicate present
    cases side <;> rfl
  have reversed : U.reverse = U := List.reverse_replicate
  have run := arcHeaderTransfer mode U (arcHeaderEnd::rest) before after
    (by cases side <;> rfl) allowed (by cases side <;> rfl) (by
      cases side <;> funext slot <;> fin_cases slot <;> first
      | rfl
      | exact congrArg (fun word => word++retainedLeft) reversed
      | exact (List.append_nil _).trans reversed)
  have length : U.length = root := List.length_replicate
  rw [length] at run
  cases side <;> exact run

private def arcHeaderReadLeft (root : ℕ) (outward : Bool) (history : List (Option Bool)) (right : List ArcHeaderSymbol) :
    let L : List ArcHeaderSymbol := history.map Sum.inr
    ArcHeaderRun (arcHeaderCfg (some .leftLayer) (arcHeaderEnd::(arcHeaderUnary root++arcHeaderEnd::
          (arcHeaderSideWord outward++(L++arcHeaderBoundary::right)))) [] [] [] [] [] [])
      (arcHeaderCfg (some (.rightLayer outward)) right (arcHeaderUnary root) [] [] L.reverse [] [])
      (root+L.length+4) := by
  let L : List ArcHeaderSymbol := history.map Sum.inr
  let U := arcHeaderUnary root
  let afterSide := L++arcHeaderBoundary::right
  let afterRoot := arcHeaderSideWord outward++afterSide
  let suffix := U++arcHeaderEnd::afterRoot
  have layer := arcHeaderOne (arcHeaderLayerStep none 0 suffix [] [])
  have rootRun := arcHeaderReadRoot none root afterRoot [] []
  simp only [Option.isNone,Option.isSome,ite_true,Bool.false_eq_true,ite_false,List.append_nil] at rootRun
  have side := arcHeaderOne (arcHeaderSideStep none outward afterSide U [] [])
  let before := arcHeaderTapes afterSide U [] [] [] [] []
  let held := arcHeaderTapes right U [] [] L.reverse [] []
  have allowed (value : ArcHeaderSymbol) (present : value ∈ L) :
      (arcHeaderMove (.leftHistory outward)).accept (some value) = true := by
    obtain ⟨mark,_,rfl⟩ := List.mem_map.mp present
    simp [StackPrefixMove.accept,arcHeaderMove,arcHeaderStop,arcHeaderBoundary]
  have save : ArcHeaderRun ⟨some (.leftHistory outward),arcHeaderInitial,before⟩
      ⟨some (.rightLayer outward),arcHeaderInitial,held⟩ (L.length+1) := by
    refine arcHeaderTransfer (.leftHistory outward) L (arcHeaderBoundary::right) before held rfl allowed rfl ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have all := arcHeaderThen (arcHeaderThen (arcHeaderThen layer rootRun) side) save
  change ArcHeaderRun _ _ (root+L.length+4)
  exact arcHeaderWithin all (by omega)

private def arcHeaderReadRight (root : ℕ) (lout rout : Bool) (right lroot left : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (.rightLayer lout)) (arcHeaderEnd::(arcHeaderUnary root++arcHeaderEnd::
        (arcHeaderSideWord rout++right))) lroot [] [] left [] [])
      (arcHeaderCfg (some (arcHeaderAfterRightSide lout rout)) right lroot (arcHeaderUnary root) [] left [] []) (root+3) := by
  let tail := arcHeaderSideWord rout++right
  let word := arcHeaderUnary root++arcHeaderEnd::tail
  have layer := arcHeaderOne (arcHeaderLayerStep (some lout) 0 word lroot left)
  have rootRun := arcHeaderReadRoot (some lout) root tail lroot left
  have side := arcHeaderOne (arcHeaderSideStep (some lout) rout right lroot (arcHeaderUnary root) left)
  exact arcHeaderWithin (arcHeaderThen (arcHeaderThen layer rootRun) side) (by omega)

private def arcHeaderSaveRight (kind : SteinerForestArcKind) (right lroot rroot left : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (.rightHistory kind)) right lroot rroot [] left [] [])
      (arcHeaderCfg (some (.compareRoots kind)) [] lroot rroot [] left right.reverse []) (right.length+1) := by
  let before := arcHeaderTapes right lroot rroot [] left [] []
  let after := arcHeaderTapes [] lroot rroot [] left right.reverse []
  refine arcHeaderTransferAll (.rightHistory kind) right before after rfl rfl ?_
  funext i
  fin_cases i <;> first | rfl | exact List.append_nil _

private def arcHeaderCompareResult (kind : SteinerForestArcKind) (a b seen : ℕ) (left right : List ArcHeaderSymbol) :
    steinerUnaryForestArcHeaderMachine.Cfg :=
  if a = b then arcHeaderCfg (some (.emitSecond kind)) [] [] [] (arcHeaderUnary (seen+a)) left right []
  else arcHeaderCfg none [] [] [] [] [] [] [arcHeaderBoundary]

private noncomputable def arcHeaderCompare (kind : SteinerForestArcKind) (a b seen : ℕ) (left right : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (.compareRoots kind)) [] (arcHeaderUnary a) (arcHeaderUnary b)
        (arcHeaderUnary seen) left right [])
      (arcHeaderCompareResult kind a b seen left right) (a+b+seen+left.length+right.length+2) := by
  induction a generalizing b seen with
  | zero =>
    cases b with
    | zero =>
      have one := arcHeaderOne (arcHeaderCompareStep kind [] [] (arcHeaderUnary seen) left right)
      apply arcHeaderWithin one
      omega
    | succ b =>
      have one := arcHeaderOne (arcHeaderCompareStep kind [] (arcHeaderUnary (b+1)) (arcHeaderUnary seen) left right)
      have erase := arcHeaderRejectLists [] [] (arcHeaderUnary b) (arcHeaderUnary seen) left right []
      apply arcHeaderWithin (arcHeaderThen one erase)
      simp only [arcHeaderUnary,List.length_replicate,List.length_nil]
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have one := arcHeaderOne (arcHeaderCompareStep kind (arcHeaderUnary (a+1)) [] (arcHeaderUnary seen) left right)
      have erase := arcHeaderRejectLists [] (arcHeaderUnary a) [] (arcHeaderUnary seen) left right []
      apply arcHeaderWithin (arcHeaderThen one erase)
      simp only [arcHeaderUnary,List.length_replicate,List.length_nil]
      omega
    | succ b =>
      have one := arcHeaderOne
        (arcHeaderCompareStep kind (arcHeaderUnary (a+1)) (arcHeaderUnary (b+1)) (arcHeaderUnary seen) left right)
      have remaining := ih b (seen+1)
      have count : seen+1+a = seen+(a+1) := by omega
      have result : arcHeaderCompareResult kind a b (seen+1) left right =
          arcHeaderCompareResult kind (a+1) (b+1) seen left right := by
        simp only [arcHeaderCompareResult,Nat.succ.injEq,count]
      rw [result] at remaining
      exact arcHeaderWithin (arcHeaderThen one remaining) (by omega)

private def arcHeaderAcceptedWord (kind : SteinerForestArcKind) (root : ℕ) (left right : List ArcHeaderSymbol) :
    List ArcHeaderSymbol :=
  let first := if kind = .inward then right else left
  let second := if kind = .inward then left else right
  arcHeaderKindMark kind :: (arcHeaderUnary root ++ arcHeaderEnd :: (first++arcHeaderBoundary::second))

private def arcHeaderEmit (kind : SteinerForestArcKind) (root : ℕ) (left right : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (.emitSecond kind)) [] [] [] (arcHeaderUnary root) left.reverse right.reverse [])
      (arcHeaderCfg none [] [] [] [] [] [] (arcHeaderAcceptedWord kind root left right))
      (root+left.length+right.length+3) := by
  let first := if kind = .inward then right else left
  let second := if kind = .inward then left else right
  let heldLeft := if kind = .inward then [] else left.reverse
  let heldRight := if kind = .inward then right.reverse else []
  let U := arcHeaderUnary root
  let before := arcHeaderTapes [] [] [] U left.reverse right.reverse []
  let middle := arcHeaderTapes [] [] [] U heldLeft heldRight (arcHeaderBoundary::second)
  let tail := arcHeaderEnd :: (first++arcHeaderBoundary::second)
  let almost := arcHeaderTapes [] [] [] U [] [] tail
  let complete := arcHeaderTapes [] [] [] [] [] [] (arcHeaderAcceptedWord kind root left right)
  have emitTail : ArcHeaderRun ⟨some (.emitSecond kind),arcHeaderInitial,before⟩
      ⟨some (.emitFirst kind),arcHeaderInitial,middle⟩ (second.reverse.length+1) := by
    refine arcHeaderTransferAll (.second kind) second.reverse before middle (by cases kind <;> rfl) rfl ?_
    have word : second.reverse.reverse++[] = second := (List.append_nil _).trans (List.reverse_reverse _)
    cases kind <;> funext i <;> fin_cases i <;> first | rfl | exact congrArg (List.cons arcHeaderBoundary) word
  have emitHead : ArcHeaderRun ⟨some (.emitFirst kind),arcHeaderInitial,middle⟩
      ⟨some (.emitRoot kind),arcHeaderInitial,almost⟩ (first.reverse.length+1) := by
    refine arcHeaderTransferAll (.first kind) first.reverse middle almost (by cases kind <;> rfl) rfl ?_
    cases kind <;> funext i <;> fin_cases i <;> first
    | rfl
    | exact congrArg (fun word => arcHeaderEnd::(word++arcHeaderBoundary::second)) (List.reverse_reverse _)
  have emitRoot : ArcHeaderRun ⟨some (.emitRoot kind),arcHeaderInitial,almost⟩
      ⟨none,arcHeaderInitial,complete⟩ (U.length+1) := by
    refine arcHeaderTransferAll (.root kind) U almost complete rfl rfl ?_
    have reversed : U.reverse = U := List.reverse_replicate
    funext i
    fin_cases i <;> first | rfl | exact congrArg (fun word => arcHeaderKindMark kind::(word++tail)) reversed
  rw [List.length_reverse] at emitHead emitTail
  have rootLength : U.length = root := List.length_replicate
  rw [rootLength] at emitRoot
  have all := arcHeaderThen (arcHeaderThen emitTail emitHead) emitRoot
  refine arcHeaderWithin all ?_
  cases kind <;> simp [first,second] <;> omega

private noncomputable def arcHeaderConclude (kind : SteinerForestArcKind) (a b : ℕ) (left right : List ArcHeaderSymbol) :
    ArcHeaderRun (arcHeaderCfg (some (.compareRoots kind)) [] (arcHeaderUnary a) (arcHeaderUnary b)
        [] left.reverse right.reverse [])
      (arcHeaderCfg none [] [] [] [] [] []
        (if a = b then arcHeaderAcceptedWord kind a left right else [arcHeaderBoundary]))
      (2*(a+b+left.length+right.length)+5) := by
  have compare := arcHeaderCompare kind a b 0 left.reverse right.reverse
  by_cases same : a = b
  · subst b
    simp only [arcHeaderCompareResult,ite_true,Nat.zero_add,List.length_reverse] at compare
    simp only [ite_true]
    apply arcHeaderWithin (arcHeaderThen compare (arcHeaderEmit kind a left right))
    omega
  · simp only [arcHeaderCompareResult,same,ite_false,Nat.add_zero,List.length_reverse] at compare
    simp only [same,ite_false]
    exact arcHeaderWithin compare (by omega)

private def arcHeaderHistoryWord (fields : SteinerForestRankFields) : List ArcHeaderSymbol :=
  (encodeSteinerUnaryHistoryLabels fields.history).map Sum.inr

private def arcHeaderVertexBody (fields : SteinerForestRankFields) : List ArcHeaderSymbol :=
  arcHeaderUnary fields.root++arcHeaderEnd::(arcHeaderSideWord fields.outward++arcHeaderHistoryWord fields)

private theorem arcHeaderVertexShape (fields : SteinerForestRankFields) :
    (encodeSteinerUnaryForestVertexFields fields).map Sum.inr =
      arcHeaderUnary fields.layer++arcHeaderEnd::arcHeaderVertexBody fields := arcHeaderFrame fields

private theorem arcHeaderVertexLength (fields : SteinerForestRankFields) :
    ((encodeSteinerUnaryForestVertexFields fields).map (Sum.inr : Option Bool → ArcHeaderSymbol)).length =
      fields.layer+fields.root+(arcHeaderSideWord fields.outward).length+(arcHeaderHistoryWord fields).length+2 := by
  rw [arcHeaderVertexShape]
  simp only [arcHeaderVertexBody,arcHeaderUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem arcHeaderSideLength_ge (outward : Bool) : 1 ≤ (arcHeaderSideWord outward).length := by
  cases outward <;> decide

private noncomputable def arcHeaderEvaluateRight (left right : SteinerForestRankFields) (lzero : left.layer = 0) :
    let raw := (encodeSteinerUnaryForestVertexFields right).map Sum.inr
    let history := arcHeaderHistoryWord left
    ArcHeaderRun (arcHeaderCfg (some (.rightLayer left.outward)) raw (arcHeaderUnary left.root) [] [] history.reverse [] [])
      (arcHeaderCfg none [] [] [] [] [] [] (steinerUnaryForestArcHeaderAnswer (left,right)))
        (3*(raw.length+left.root+history.length)+8) := by
  let raw : List ArcHeaderSymbol := (encodeSteinerUnaryForestVertexFields right).map Sum.inr
  let L := arcHeaderHistoryWord left
  let R := arcHeaderHistoryWord right
  let U := arcHeaderUnary left.root
  let V := arcHeaderUnary right.root
  let suffix := arcHeaderVertexBody right
  have shape : raw = arcHeaderUnary right.layer++arcHeaderEnd::suffix := arcHeaderVertexShape right
  have size : raw.length = right.layer+right.root+(arcHeaderSideWord right.outward).length+R.length+2 :=
    arcHeaderVertexLength right
  have sideSize := arcHeaderSideLength_ge right.outward
  change ArcHeaderRun (arcHeaderCfg (some (.rightLayer left.outward)) raw U [] [] L.reverse [] [])
    (arcHeaderCfg none [] [] [] [] [] [] (steinerUnaryForestArcHeaderAnswer (left,right))) (3*(raw.length+left.root+L.length)+8)
  by_cases rzero : right.layer = 0
  · have rootHead : raw = arcHeaderEnd::suffix := by
      rw [shape,rzero]
      rfl
    rw [rootHead]
    have parsed := arcHeaderReadRight right.root left.outward right.outward R U L.reverse
    change ArcHeaderRun (arcHeaderCfg (some (.rightLayer left.outward)) (arcHeaderEnd::suffix) U [] [] L.reverse [] [])
      (arcHeaderCfg (some (arcHeaderAfterRightSide left.outward right.outward)) R U V [] L.reverse [] []) _ at parsed
    cases choose : forestArcHeaderKind left.outward right.outward with
    | none =>
      simp only [arcHeaderAfterRightSide,choose] at parsed
      have deny := arcHeaderRejectLists R U V [] L.reverse [] []
      have model : steinerUnaryForestArcHeaderAnswer (left,right) = [arcHeaderBoundary] := by
        simp [steinerUnaryForestArcHeaderAnswer,steinerForestArcHeader,lzero,rzero,choose,encodeSteinerUnaryForestArcHeaderAnswer]
      rw [model]
      apply arcHeaderWithin (arcHeaderThen parsed deny)
      simp only [U,V,arcHeaderUnary,List.length_replicate,List.length_reverse,List.length_nil]
      rw [← rootHead]
      omega
    | some kind =>
      simp only [arcHeaderAfterRightSide,choose] at parsed
      have save := arcHeaderSaveRight kind R U V L.reverse
      have decide := arcHeaderConclude kind left.root right.root L R
      have model : (if left.root = right.root then arcHeaderAcceptedWord kind left.root L R else [arcHeaderBoundary]) =
          steinerUnaryForestArcHeaderAnswer (left,right) := by
        by_cases same : left.root = right.root
        · cases kind <;> simp [steinerUnaryForestArcHeaderAnswer,steinerForestArcHeader,encodeSteinerUnaryForestArcHeaderAnswer,
            lzero,rzero,same,choose,arcHeaderAcceptedWord,L,R,arcHeaderHistoryWord]
        · simp [steinerUnaryForestArcHeaderAnswer,steinerForestArcHeader,encodeSteinerUnaryForestArcHeaderAnswer,lzero,rzero,same]
      rw [model] at decide
      apply arcHeaderWithin (arcHeaderThen (arcHeaderThen parsed save) decide)
      rw [← rootHead]
      omega
  · rw [shape]
    let tail := (arcHeaderUnary right.layer++arcHeaderEnd::suffix).tail
    have read := arcHeaderOne (arcHeaderLayerStep (some left.outward) right.layer suffix U L.reverse)
    simp only [rzero,ite_false] at read
    have deny := arcHeaderRejectLists tail U [] [] L.reverse [] []
    have model : steinerUnaryForestArcHeaderAnswer (left,right) = [arcHeaderBoundary] := by
      simp [steinerUnaryForestArcHeaderAnswer,steinerForestArcHeader,encodeSteinerUnaryForestArcHeaderAnswer,lzero,rzero]
    rw [model]
    apply arcHeaderWithin (arcHeaderThen read deny)
    have unread : tail.length ≤ raw.length := by rw [shape]; rw [List.length_tail]; omega
    rw [← shape]
    simp only [List.length_reverse,List.length_nil,U,arcHeaderUnary,List.length_replicate]
    omega

private theorem arcHeaderInputLength (left right : SteinerForestRankFields) :
    (encodeSteinerUnaryForestArcHeader (left,right)).length =
      ((encodeSteinerUnaryForestVertexFields left).map (Sum.inr : Option Bool → ArcHeaderSymbol)).length+
        ((encodeSteinerUnaryForestVertexFields right).map (Sum.inr : Option Bool → ArcHeaderSymbol)).length+1 := by
  simp only [encodeSteinerUnaryForestArcHeader,List.length_append,List.length_cons]
  omega

private theorem arcHeaderInit (word : List ArcHeaderSymbol) :
    initList steinerUnaryForestArcHeaderMachine word = arcHeaderCfg (some .leftLayer) word [] [] [] [] [] [] := by
  apply arcHeaderCfg_eq <;> rfl

private theorem arcHeaderDone (word : List ArcHeaderSymbol) :
    haltList steinerUnaryForestArcHeaderMachine word = arcHeaderCfg none [] [] [] [] [] [] word := by
  apply arcHeaderCfg_eq <;> rfl

/-- An accepted header uses one root and two original history words, within the original frame size. -/
theorem steinerUnaryForestArcHeaderAnswer_length_le (pair : SteinerForestRankFields × SteinerForestRankFields) :
    (steinerUnaryForestArcHeaderAnswer pair).length ≤ (encodeSteinerUnaryForestArcHeader pair).length := by
  rcases pair with ⟨left,right⟩
  rw [arcHeaderInputLength,arcHeaderVertexLength,arcHeaderVertexLength]
  unfold steinerUnaryForestArcHeaderAnswer steinerForestArcHeader
  split
  · cases choice : forestArcHeaderKind left.outward right.outward with
    | none => simp [encodeSteinerUnaryForestArcHeaderAnswer]
    | some kind =>
      cases kind <;> simp only [Option.map_some,encodeSteinerUnaryForestArcHeaderAnswer,arcHeaderUnary,
        List.length_cons,List.length_append,List.length_replicate] <;>
        dsimp only [arcHeaderHistoryWord] <;> omega
  · simp [encodeSteinerUnaryForestArcHeaderAnswer]

/-- The native header check gives the exact layer, root and direction test in linear time. -/
noncomputable def steinerUnaryForestArcHeaderMachine_run (pair : SteinerForestRankFields × SteinerForestRankFields) :
    let word := encodeSteinerUnaryForestArcHeader pair
    TM2OutputsInTime steinerUnaryForestArcHeaderMachine word (some (steinerUnaryForestArcHeaderAnswer pair))
      (5*word.length+15) := by
  rcases pair with ⟨left,right⟩
  let word := encodeSteinerUnaryForestArcHeader (left,right)
  let raw : List ArcHeaderSymbol := (encodeSteinerUnaryForestVertexFields right).map Sum.inr
  let L := arcHeaderHistoryWord left
  let suffix := arcHeaderUnary left.root++arcHeaderEnd::(arcHeaderSideWord left.outward++(L++arcHeaderBoundary::raw))
  have shape : word = arcHeaderUnary left.layer++arcHeaderEnd::suffix := by
    change (encodeSteinerUnaryForestVertexFields left).map Sum.inr++arcHeaderBoundary::raw = _
    rw [arcHeaderVertexShape left]
    simp only [arcHeaderVertexBody,suffix,L,List.append_assoc,List.cons_append]
  have size : word.length = left.layer+left.root+(arcHeaderSideWord left.outward).length+L.length+raw.length+3 := by
    rw [arcHeaderInputLength,arcHeaderVertexLength left]
    change left.layer+left.root+(arcHeaderSideWord left.outward).length+L.length+2+raw.length+1 = _
    omega
  change ArcHeaderRun (initList _ word) (haltList _ _) _
  rw [arcHeaderInit,arcHeaderDone]
  by_cases lzero : left.layer = 0
  · have lead : word = arcHeaderEnd::suffix := by
      rw [shape,lzero]
      rfl
    have beginning := arcHeaderReadLeft left.root left.outward (encodeSteinerUnaryHistoryLabels left.history) raw
    have endRun := arcHeaderEvaluateRight left right lzero
    rw [lead]
    apply arcHeaderWithin (arcHeaderThen beginning endRun)
    change left.root+L.length+4+(3*(raw.length+left.root+L.length)+8) ≤ 5*word.length+15
    omega
  · let tail := (arcHeaderUnary left.layer++arcHeaderEnd::suffix).tail
    have fail := arcHeaderOne (arcHeaderLayerStep none left.layer suffix [] [])
    simp only [lzero,ite_false] at fail
    have deny := arcHeaderRejectLists tail [] [] [] [] [] []
    have model : steinerUnaryForestArcHeaderAnswer (left,right) = [arcHeaderBoundary] := by
      simp [steinerUnaryForestArcHeaderAnswer,steinerForestArcHeader,encodeSteinerUnaryForestArcHeaderAnswer,lzero]
    rw [shape,model]
    apply arcHeaderWithin (arcHeaderThen fail deny)
    have unread : tail.length ≤ word.length := by rw [shape]; rw [List.length_tail]; omega
    simp only [List.length_nil,Nat.add_zero]
    change 1+(tail.length+1) ≤ 5*word.length+15
    omega

/-- The checked header, including rejection, has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestArcHeaderMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestArcHeader id steinerUnaryForestArcHeaderAnswer where
  tm := steinerUnaryForestArcHeaderMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X+Polynomial.C 15
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestArcHeaderMachine_run input

end OnlineReachabilityPreservers
