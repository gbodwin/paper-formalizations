import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestArcHeaderMachine
import OnlineReachabilityPreservers.SteinerUnaryForestPathQueriesMachine
import OnlineReachabilityPreservers.SteinerUnaryHistoryChildMachine

/-! Select exactly the immediate tree steps and the empty-history root bridge. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A valid local shape supplies the oriented root and the complete longer history.
For a root bridge the history is empty, so the orientation generates no links. -/
def steinerForestArcHeaderPath (header : SteinerForestArcHeader) : Option (Bool × ℕ × List ℕ) :=
  match header.kind with
  | .bridge =>
    if header.firstHistory = [] ∧ header.secondHistory = [] then some (false,header.root,[]) else none
  | .inward =>
    (steinerHistoryChildLabel header.firstHistory header.secondHistory).map fun _ =>
      (false,header.root,header.secondHistory)
  | .outward =>
    (steinerHistoryChildLabel header.firstHistory header.secondHistory).map fun _ =>
      (true,header.root,header.secondHistory)

/-- The decoded pair selects an oriented path exactly when its header and history shape pass. -/
def steinerForestFieldsArcPath (left right : SteinerForestRankFields) : Option (Bool × ℕ × List ℕ) :=
  (steinerForestArcHeader left right).bind steinerForestArcHeaderPath

private abbrev ShapeSymbol := SteinerForestArcHeaderSymbol
private def shapeBoundary : ShapeSymbol := Sum.inl ()
private def shapeEnd : ShapeSymbol := Sum.inr none
private def shapeTally : ShapeSymbol := Sum.inr (some true)
private def shapeMark : ShapeSymbol := Sum.inr (some false)
private def shapeUnary (n : ℕ) : List ShapeSymbol := List.replicate n shapeTally
private def shapeHistory (history : List ℕ) : List ShapeSymbol :=
  (encodeSteinerUnaryHistoryLabels history).map Sum.inr

/-- The positive result is exactly the tagged path-query input. The outer symbol marks an invalid pair. -/
def encodeSteinerUnaryForestArcPath (path : Option (Bool × ℕ × List ℕ)) : List SteinerForestArcHeaderSymbol :=
  match path with
  | none => [shapeBoundary]
  | some fields => (encodeSteinerUnaryForestPathQueries fields).map Sum.inr

/-- Encode the selected path, or the rejection marker, from a candidate header. -/
def steinerUnaryForestArcShapeAnswer (header : Option SteinerForestArcHeader) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestArcPath (header.bind steinerForestArcHeaderPath)

private abbrev ShapeChild := steinerUnaryHistoryChildMachine
private instance : Fintype ShapeChild.Λ := ShapeChild.ΛFin
private instance : Fintype ShapeChild.σ := ShapeChild.σFin

private inductive ShapeLabel where
  | kind | root (kind : SteinerForestArcKind) | bridgeFirst | bridgeLast
  | parent (outward : Bool) | copyChild (outward : Bool) | prepareChild (outward : Bool) | prepareParent (outward : Bool)
  | compare (outward : Bool) (label : ShapeChild.Λ) | result (outward : Bool) | clearLabel (outward : Bool)
  | emitChild (outward : Bool) | emitRoot (outward : Bool) | reject
  deriving Fintype

private abbrev ShapeRegister := Option ShapeSymbol × ShapeChild.σ
private abbrev ShapeTapes := Fin 10 → List ShapeSymbol
private abbrev ShapeCode := StackMachineTag.Program (Fin 10) ShapeSymbol ShapeLabel ShapeRegister

private def shapeInitial : ShapeRegister := (none,ShapeChild.initialState)
private def shapeRecord (seen : Option ShapeSymbol) : ShapeRegister := (seen,ShapeChild.initialState)
private def shapeGoto (label : ShapeLabel) : ShapeCode :=
  load (fun _ => shapeInitial) (goto fun _ => label)
private def shapeRead (slot : Fin 10) (rest : ShapeCode) : ShapeCode :=
  pop slot (fun _ => shapeRecord) rest
private def shapeDrain : StackTapeDrain (Fin 10) ShapeSymbol ShapeLabel ShapeRegister where
  ports := List.finRange 10
  complete := List.mem_finRange
  output := 9
  mark := shapeBoundary
  again := .reject
  initial := shapeInitial
  record := shapeRecord
  read := Prod.fst
  read_record _ := rfl

private def shapeChildSlots : Fin 4 ↪ Fin 10 where
  toFun := ![4,5,6,7]
  inj' := by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all

private def shapeChildTag (outward : Bool) :
    StackMachineTag (Option Bool) ShapeSymbol ShapeChild.Λ ShapeLabel ShapeChild.σ ShapeRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := .compare outward
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private inductive ShapeMove where
  | root (kind : SteinerForestArcKind) | parent (outward : Bool)
  | prepChild (outward : Bool) | prepParent (outward : Bool)
  | emitChild (outward : Bool) | emitRoot (outward : Bool)

private def shapeSource : ShapeMove → Fin 10
  | .root _ | .parent _ => 0
  | .prepChild _ => 3
  | .prepParent _ => 2
  | .emitChild _ => 8
  | .emitRoot _ => 1

private def shapeDest : ShapeMove → Fin 10
  | .root _ => 1
  | .parent _ => 2
  | .prepChild _ | .prepParent _ => 4
  | .emitChild _ | .emitRoot _ => 9

private def shapeStop : ShapeMove → Option ShapeSymbol
  | .root _ => some shapeEnd
  | .parent _ => some shapeBoundary
  | _ => none

private def shapeInsert : ShapeMove → List ShapeSymbol
  | .prepChild _ => [shapeEnd]
  | .emitChild _ => [shapeMark]
  | .emitRoot outward => [Sum.inr (some outward)]
  | _ => []

private def shapeFrom : ShapeMove → ShapeLabel
  | .root kind => .root kind
  | .parent outward => .parent outward
  | .prepChild outward => .prepareChild outward
  | .prepParent outward => .prepareParent outward
  | .emitChild outward => .emitChild outward
  | .emitRoot outward => .emitRoot outward

private def shapeAfterRoot : SteinerForestArcKind → ShapeLabel
  | .inward => .parent false
  | .outward => .parent true
  | .bridge => .bridgeFirst

private def shapeAfter : ShapeMove → Option ShapeLabel
  | .root kind => some (shapeAfterRoot kind)
  | .parent outward => some (.copyChild outward)
  | .prepChild outward => some (.prepareParent outward)
  | .prepParent outward => some (.compare outward ShapeChild.main)
  | .emitChild outward => some (.emitRoot outward)
  | .emitRoot _ => none

private def shapeMove (phase : ShapeMove) : StackPrefixMove (Fin 10) ShapeSymbol ShapeLabel ShapeRegister where
  source := shapeSource phase
  destination := shapeDest phase
  apart := by cases phase <;> decide +revert
  delimiter := shapeStop phase
  insert := shapeInsert phase
  again := shapeFrom phase
  after := shapeAfter phase
  initial := shapeInitial
  record := shapeRecord
  read := Prod.fst
  read_record _ := rfl

private def shapeProgram : ShapeLabel → ShapeCode
  | .kind => shapeRead 0 <| branch (fun r => r.1 == some shapeMark) (shapeGoto (.root .inward)) <|
      branch (fun r => r.1 == some shapeTally) (shapeGoto (.root .outward)) <|
        branch (fun r => r.1 == some shapeEnd) (shapeGoto (.root .bridge)) (shapeGoto .reject)
  | .root kind => (shapeMove (.root kind)).code
  | .bridgeFirst => shapeRead 0 <| branch (fun r => r.1 == some shapeBoundary)
      (shapeGoto .bridgeLast) (shapeGoto .reject)
  | .bridgeLast => shapeRead 0 <| branch (fun r => r.1.isNone)
      (shapeGoto (.emitChild false)) (shapeGoto .reject)
  | .parent outward => (shapeMove (.parent outward)).code
  | .copyChild outward =>
    shapeRead 0 <| branch (fun r => r.1.isSome)
      (push 3 (fun r => r.1.getD shapeBoundary) <|
        push 8 (fun r => r.1.getD shapeBoundary) (shapeGoto (.copyChild outward)))
      (shapeGoto (.prepareChild outward))
  | .prepareChild outward => (shapeMove (.prepChild outward)).code
  | .prepareParent outward => (shapeMove (.prepParent outward)).code
  | .compare outward label => StackIndexEmbedding.statement shapeChildSlots
      ((shapeChildTag outward).returningStatement (.result outward) (ShapeChild.m label))
  | .result outward => shapeRead 7 <| branch (fun r => r.1 == some shapeTally)
      (shapeGoto (.clearLabel outward)) (shapeGoto .reject)
  | .clearLabel outward => shapeRead 7 <| branch (fun r => r.1.isSome)
      (shapeGoto (.clearLabel outward)) (shapeGoto (.emitChild outward))
  | .emitChild outward => (shapeMove (.emitChild outward)).code
  | .emitRoot outward => (shapeMove (.emitRoot outward)).code
  | .reject => shapeDrain.code

/-- Check for the strict child relation or the empty root bridge and retain the exact query path. -/
abbrev steinerUnaryForestArcShapeMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 9
  Γ _ := ShapeSymbol
  Λ := ShapeLabel
  σ := ShapeRegister
  m := shapeProgram
  main := .kind
  initialState := shapeInitial

private def shapeTapes (raw root parent copied comparison witness saved output : List ShapeSymbol) : ShapeTapes :=
  ![raw,root,parent,copied,comparison,[],[],witness,saved,output]

private def shapeCfg (label : Option ShapeLabel) (raw root parent copied comparison witness saved output : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.Cfg :=
  ⟨label,shapeInitial,shapeTapes raw root parent copied comparison witness saved output⟩

private abbrev ShapeRun (a b : steinerUnaryForestArcShapeMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestArcShapeMachine.step a (some b) clock

private def shapeOne {a b : steinerUnaryForestArcShapeMachine.Cfg}
    (step : steinerUnaryForestArcShapeMachine.step a = some b) : ShapeRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def shapeThen {a b c : steinerUnaryForestArcShapeMachine.Cfg} {x y : ℕ}
    (first : ShapeRun a b x) (next : ShapeRun b c y) : ShapeRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def shapeWithin {a b : steinerUnaryForestArcShapeMachine.Cfg} {x y : ℕ}
    (run : ShapeRun a b x) (fits : x ≤ y) : ShapeRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem shapeCfg_ext {a b : steinerUnaryForestArcShapeMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem shapeMoveCode (phase : ShapeMove) :
    shapeProgram (shapeMove phase).again = (shapeMove phase).code := by cases phase <;> rfl

private def shapeTransfer (phase : ShapeMove) (word boundary : List ShapeSymbol) (first last : ShapeTapes)
    (input : first (shapeSource phase) = word++boundary)
    (allowed : ∀ symbol ∈ word, (shapeMove phase).accept (some symbol) = true)
    (stop : (shapeMove phase).accept boundary.head? = false)
    (output : (shapeMove phase).afterTapes word boundary first = last) :
    ShapeRun ⟨some (shapeFrom phase),shapeInitial,first⟩ ⟨shapeAfter phase,shapeInitial,last⟩ (word.length+1) := by
  have moved := (shapeMove phase).run (shapeMoveCode phase) word boundary first input allowed stop
  rw [output] at moved
  exact moved

private def shapeTransferAll (phase : ShapeMove) (word : List ShapeSymbol) (first last : ShapeTapes)
    (input : first (shapeSource phase) = word)
    (noDelimiter : (shapeMove phase).delimiter = none)
    (output : (shapeMove phase).afterTapes word [] first = last) :
    ShapeRun ⟨some (shapeFrom phase),shapeInitial,first⟩ ⟨shapeAfter phase,shapeInitial,last⟩ (word.length+1) := by
  have moved := (shapeMove phase).runAll (shapeMoveCode phase) word first input noDelimiter
  rw [output] at moved
  exact moved

private noncomputable def shapeReject (raw root parent copied comparison witness saved output : List ShapeSymbol) :
    ShapeRun (shapeCfg (some .reject) raw root parent copied comparison witness saved output)
      (shapeCfg none [] [] [] [] [] [] [] [shapeBoundary])
      (raw.length+root.length+parent.length+copied.length+comparison.length+witness.length+saved.length+output.length+1) := by
  let first := shapeTapes raw root parent copied comparison witness saved output
  have run := shapeDrain.run (host := shapeProgram) rfl first
  have lengths : StackTapeDrain.mass first =
      raw.length+root.length+parent.length+copied.length+comparison.length+witness.length+saved.length+output.length := by
    simp only [first,StackTapeDrain.mass,Fin.sum_univ_succ,Fin.sum_univ_zero,shapeTapes,
      Matrix.cons_val_zero,Matrix.cons_val_succ,List.length_nil]
    omega
  have done : (⟨none,shapeInitial,Function.update (fun _ : Fin 10 => ([] : List ShapeSymbol)) 9 [shapeBoundary]⟩ :
      steinerUnaryForestArcShapeMachine.Cfg) = shapeCfg none [] [] [] [] [] [] [] [shapeBoundary] := by
    apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  change EvalsToInTime steinerUnaryForestArcShapeMachine.step _ (some (⟨none,shapeInitial,
    Function.update (fun _ : Fin 10 => []) 9 [shapeBoundary]⟩ : steinerUnaryForestArcShapeMachine.Cfg)) _ at run
  rw [lengths,done] at run
  exact run

private def shapeKindMark : SteinerForestArcKind → ShapeSymbol
  | .inward => shapeMark
  | .outward => shapeTally
  | .bridge => shapeEnd

private theorem shapeKindStep (kind : SteinerForestArcKind) (rest : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step (shapeCfg (some .kind) (shapeKindMark kind::rest) [] [] [] [] [] [] []) =
      some (shapeCfg (some (.root kind)) rest [] [] [] [] [] [] []) := by
  cases kind <;> apply congrArg some <;> apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem shapeKindReject :
    steinerUnaryForestArcShapeMachine.step (shapeCfg (some .kind) [shapeBoundary] [] [] [] [] [] [] []) =
      some (shapeCfg (some .reject) [] [] [] [] [] [] [] []) := by
  apply congrArg some
  apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private def shapeReadRoot (kind : SteinerForestArcKind) (root : ℕ) (tail : List ShapeSymbol) :
    ShapeRun (shapeCfg (some (.root kind)) (shapeUnary root++shapeEnd::tail) [] [] [] [] [] [] [])
      (shapeCfg (some (shapeAfterRoot kind)) tail (shapeUnary root) [] [] [] [] [] []) (root+1) := by
  let moved := shapeTransfer (.root kind) (shapeUnary root) (shapeEnd::tail)
    (shapeTapes (shapeUnary root++shapeEnd::tail) [] [] [] [] [] [] [])
    (shapeTapes tail (shapeUnary root) [] [] [] [] [] []) rfl ?_ rfl ?_
  · simpa only [shapeUnary,List.length_replicate,shapeCfg,shapeFrom,shapeAfter] using moved
  · intro symbol present
    obtain rfl := List.eq_of_mem_replicate present
    rfl
  · funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans List.reverse_replicate

private theorem shapeHistoryInner (history : List ℕ) {symbol : ShapeSymbol}
    (present : symbol ∈ shapeHistory history) : symbol ≠ shapeBoundary := by
  obtain ⟨mark,_,rfl⟩ := List.mem_map.mp present
  simp [shapeBoundary]

private def shapeReadParent (outward : Bool) (root : ℕ) (parent : List ℕ) (child : List ShapeSymbol) :
    let word := shapeHistory parent
    ShapeRun (shapeCfg (some (.parent outward)) (word++shapeBoundary::child) (shapeUnary root) [] [] [] [] [] [])
      (shapeCfg (some (.copyChild outward)) child (shapeUnary root) word.reverse [] [] [] [] []) (word.length+1) := by
  let word := shapeHistory parent
  refine shapeTransfer (.parent outward) word (shapeBoundary::child)
    (shapeTapes (word++shapeBoundary::child) (shapeUnary root) [] [] [] [] [] [])
    (shapeTapes child (shapeUnary root) word.reverse [] [] [] [] []) rfl ?_ rfl ?_
  · intro symbol present
    have different := shapeHistoryInner parent present
    simp [shapeMove,shapeStop,StackPrefixMove.accept,different]
  · funext i
    fin_cases i <;> first | rfl | exact List.append_nil _

private theorem shapeCopyStep (outward : Bool) (root parent held : List ShapeSymbol) (value : ShapeSymbol)
    (rest : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step
      (shapeCfg (some (.copyChild outward)) (value::rest) root parent held [] [] held []) =
      some (shapeCfg (some (.copyChild outward)) rest root parent (value::held) [] [] (value::held) []) := by
  apply congrArg some
  apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private def shapeCopy (outward : Bool) (root parent raw held : List ShapeSymbol) :
    ShapeRun (shapeCfg (some (.copyChild outward)) raw root parent held [] [] held [])
      (shapeCfg (some (.prepareChild outward)) [] root parent (raw.reverse++held) [] [] (raw.reverse++held) [])
      (raw.length+1) := by
  induction raw generalizing held with
  | nil =>
    refine shapeOne (congrArg some ?_)
    apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons value rest ih =>
    have step := shapeOne (shapeCopyStep outward root parent held value rest)
    have next := ih (value::held)
    have count : 1+(rest.length+1) = (value::rest).length+1 := by simp only [List.length_cons]; omega
    rw [← count]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using shapeThen step next

private def shapePrepare (outward : Bool) (root : ℕ) (parent child : List ℕ) :
    let P := shapeHistory parent
    let C := shapeHistory child
    ShapeRun (shapeCfg (some (.prepareChild outward)) [] (shapeUnary root) P.reverse C.reverse [] [] C.reverse [])
      (shapeCfg (some (.compare outward ShapeChild.main)) [] (shapeUnary root) [] []
        ((encodeSteinerUnaryHistoryChild (parent,child)).map Sum.inr) [] C.reverse []) (P.length+C.length+2) := by
  let P := shapeHistory parent
  let C := shapeHistory child
  let U := shapeUnary root
  let middle := shapeTapes [] U P.reverse [] (shapeEnd::C) [] C.reverse []
  let input := (encodeSteinerUnaryHistoryChild (parent,child)).map (Sum.inr : Option Bool → ShapeSymbol)
  have packed : input = P++shapeEnd::C := by
    simp only [input,encodeSteinerUnaryHistoryChild,List.map_append,List.map_cons,P,C,shapeHistory,shapeEnd]
  have moveChild := shapeTransferAll (.prepChild outward) C.reverse
    (shapeTapes [] U P.reverse C.reverse [] [] C.reverse []) middle rfl rfl (by
      funext i
      fin_cases i <;> first
      | rfl
      | exact congrArg (List.cons shapeEnd) ((List.append_nil _).trans (List.reverse_reverse _)))
  have moveParent := shapeTransferAll (.prepParent outward) P.reverse middle
    (shapeTapes [] U [] [] input [] C.reverse []) rfl rfl (by
      funext i
      fin_cases i <;> first
      | rfl
      | exact (congrArg (·++shapeEnd::C) (List.reverse_reverse _)).trans packed.symm)
  rw [List.length_reverse] at moveChild moveParent
  apply shapeWithin (shapeThen moveChild moveParent)
  change C.length+1+(P.length+1) ≤ P.length+C.length+2
  omega

private noncomputable def shapeCompare (outward : Bool) (root : ℕ) (parent child : List ℕ) :
    let input := encodeSteinerUnaryHistoryChild (parent,child)
    let witness := steinerUnaryHistoryChildAnswer (parent,child)
    let saved := (shapeHistory child).reverse
    ShapeRun (shapeCfg (some (.compare outward ShapeChild.main)) [] (shapeUnary root) [] [] (input.map Sum.inr) [] saved [])
      (shapeCfg (some (.result outward)) [] (shapeUnary root) [] [] [] (witness.map Sum.inr) saved []) (4*input.length+2) := by
  let input := encodeSteinerUnaryHistoryChild (parent,child)
  let witness := steinerUnaryHistoryChildAnswer (parent,child)
  let saved := (shapeHistory child).reverse
  let U := shapeUnary root
  let extra := shapeTapes [] U [] [] [] [] saved []
  let tag := shapeChildTag outward
  let next := ShapeLabel.result outward
  have vacant (port : Fin 4) : extra (shapeChildSlots port) = [] := by fin_cases port <;> rfl
  have enter := StackIndexEmbedding.mountedReturn_mappedSingleton shapeChildSlots tag next extra vacant
    (initList ShapeChild input) 0 input (.compare outward ShapeChild.main) shapeInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_mappedSingleton shapeChildSlots tag next extra vacant
    (haltList ShapeChild witness) 3 witness next shapeInitial rfl rfl (fun _ => rfl)
  have stage := StackIndexEmbedding.mountedReturn_run shapeChildSlots tag next extra
    (base := ShapeChild.m) (host := shapeProgram) (fun _ => rfl) (steinerUnaryHistoryChildMachine_run (parent,child))
  rw [enter,leave] at stage
  have first : Function.update extra (shapeChildSlots 0) (input.map tag.writeSymbol) =
      shapeTapes [] U [] [] (input.map Sum.inr) [] saved [] := by
    funext i
    fin_cases i <;> rfl
  have last : Function.update extra (shapeChildSlots 3) (witness.map tag.writeSymbol) =
      shapeTapes [] U [] [] [] (witness.map Sum.inr) saved [] := by
    funext i
    fin_cases i <;> rfl
  rw [first,last] at stage
  exact stage

private theorem shapeResultStep (outward accepted : Bool) (root saved rest : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step
      (shapeCfg (some (.result outward)) [] root [] [] [] (Sum.inr (some accepted)::rest) saved []) =
      some (shapeCfg (some (if accepted then .clearLabel outward else .reject)) [] root [] [] [] rest saved []) := by
  cases accepted <;> apply congrArg some <;> apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem shapeClearStep (outward : Bool) (root saved witness : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step (shapeCfg (some (.clearLabel outward)) [] root [] [] [] witness saved []) =
      some (shapeCfg (some (if witness.isEmpty then .emitChild outward else .clearLabel outward))
        [] root [] [] [] witness.tail saved []) := by
  cases witness <;> apply congrArg some <;> apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private def shapeClear (outward : Bool) (root saved witness : List ShapeSymbol) :
    ShapeRun (shapeCfg (some (.clearLabel outward)) [] root [] [] [] witness saved [])
      (shapeCfg (some (.emitChild outward)) [] root [] [] [] [] saved []) (witness.length+1) := by
  induction witness with
  | nil => exact shapeOne (shapeClearStep outward root saved [])
  | cons label witness ih =>
    have all := shapeThen (shapeOne (shapeClearStep outward root saved (label::witness))) ih
    exact shapeWithin all (by simp only [List.length_cons]; omega)

private def shapePathWord (outward : Bool) (root : ℕ) (word : List ShapeSymbol) : List ShapeSymbol :=
  Sum.inr (some outward) :: (shapeUnary root++shapeMark::word)

private theorem shapePathWord_encode (outward : Bool) (root : ℕ) (history : List ℕ) :
    shapePathWord outward root (shapeHistory history) = encodeSteinerUnaryForestArcPath (some (outward,root,history)) := by
  change shapePathWord outward root (shapeHistory history) =
    (some outward :: (List.replicate root (some true)++some false::encodeSteinerUnaryHistoryLabels history)).map Sum.inr
  simp only [shapePathWord,shapeUnary,shapeTally,shapeMark,shapeHistory,List.map_cons,List.map_append,List.map_replicate]

private def shapeEmit (outward : Bool) (root : ℕ) (child : List ShapeSymbol) :
    ShapeRun (shapeCfg (some (.emitChild outward)) [] (shapeUnary root) [] [] [] [] child.reverse [])
      (shapeCfg none [] [] [] [] [] [] [] (shapePathWord outward root child)) (root+child.length+2) := by
  let U := shapeUnary root
  let start := shapeTapes [] U [] [] [] [] child.reverse []
  let middle := shapeTapes [] U [] [] [] [] [] (shapeMark::child)
  let finish := shapeTapes [] [] [] [] [] [] [] (shapePathWord outward root child)
  have release := shapeTransferAll (.emitChild outward) child.reverse start middle rfl rfl (by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (List.cons shapeMark) ((List.append_nil _).trans (List.reverse_reverse _)))
  have addRoot := shapeTransferAll (.emitRoot outward) U middle finish rfl rfl (by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (fun word => Sum.inr (some outward)::(word++shapeMark::child)) List.reverse_replicate)
  have rootLength : U.length = root := List.length_replicate
  rw [List.length_reverse] at release
  rw [rootLength] at addRoot
  exact shapeWithin (shapeThen release addRoot) (by omega)

private theorem shapeComparisonLength (parent child : List ℕ) :
    (encodeSteinerUnaryHistoryChild (parent,child)).length =
      (shapeHistory parent).length+(shapeHistory child).length+1 := by
  simp only [encodeSteinerUnaryHistoryChild,shapeHistory,List.length_append,List.length_cons,List.length_map]
  omega

private noncomputable def shapeTreeRun (outward : Bool) (root : ℕ) (parent child : List ℕ) :
    let P := shapeHistory parent
    let C := shapeHistory child
    let answer := encodeSteinerUnaryForestArcPath
      ((steinerHistoryChildLabel parent child).map fun _ => (outward,root,child))
    ShapeRun (shapeCfg (some (.parent outward)) (P++shapeBoundary::C) (shapeUnary root) [] [] [] [] [] [])
      (shapeCfg none [] [] [] [] [] [] [] answer) (root+8*(P.length+C.length)+14) := by
  let P := shapeHistory parent
  let C := shapeHistory child
  let U := shapeUnary root
  have readParent := shapeReadParent outward root parent C
  have copy := shapeCopy outward U P.reverse C []
  rw [List.append_nil] at copy
  have setup := shapePrepare outward root parent child
  have compare := shapeCompare outward root parent child
  have size := shapeComparisonLength parent child
  change (encodeSteinerUnaryHistoryChild (parent,child)).length = P.length+C.length+1 at size
  have staged := shapeThen (shapeThen (shapeThen readParent copy) setup) compare
  change ShapeRun (shapeCfg (some (.parent outward)) (P++shapeBoundary::C) U [] [] [] [] [] [])
    (shapeCfg (some (.result outward)) [] U [] [] [] ((steinerUnaryHistoryChildAnswer (parent,child)).map Sum.inr)
      C.reverse []) (P.length+1+(C.length+1)+(P.length+C.length+2)+
        (4*(encodeSteinerUnaryHistoryChild (parent,child)).length+2)) at staged
  rw [size] at staged
  change ShapeRun (shapeCfg (some (.parent outward)) (P++shapeBoundary::C) U [] [] [] [] [] [])
    (shapeCfg none [] [] [] [] [] [] [] (encodeSteinerUnaryForestArcPath
      ((steinerHistoryChildLabel parent child).map fun _ => (outward,root,child))))
    (root+8*(P.length+C.length)+14)
  cases result : steinerHistoryChildLabel parent child with
  | none =>
    simp only [steinerUnaryHistoryChildAnswer,result,encodeSteinerUnaryHistoryChildAnswer,List.map_cons,List.map_nil] at staged
    have step := shapeOne (shapeResultStep outward false U C.reverse [])
    have clean := shapeReject [] U [] [] [] [] C.reverse []
    apply shapeWithin (shapeThen (shapeThen staged step) clean)
    simp only [U,shapeUnary,List.length_replicate,List.length_reverse,List.length_nil]
    omega
  | some label =>
    have witnessBound := steinerUnaryHistoryChildAnswer_length_le (parent,child)
    simp only [steinerUnaryHistoryChildAnswer,result] at staged witnessBound
    have witnessLength : ((encodeSteinerUnaryHistoryChildAnswer (some label)).map (Sum.inr : Option Bool → ShapeSymbol)) =
        shapeTally::shapeUnary label := by
      change ((some true::List.replicate label (some true)).map Sum.inr) = _
      simp only [shapeTally,shapeUnary,List.map_cons,List.map_replicate]
    rw [witnessLength] at staged
    rw [size] at witnessBound
    change (some true::List.replicate label (some true)).length ≤ P.length+C.length+1 at witnessBound
    simp only [List.length_cons,List.length_replicate] at witnessBound
    have step := shapeOne (shapeResultStep outward true U C.reverse (shapeUnary label))
    have discard := shapeClear outward U C.reverse (shapeUnary label)
    have emit := shapeEmit outward root C
    have output := shapePathWord_encode outward root child
    change shapePathWord outward root C = _ at output
    rw [output] at emit
    apply shapeWithin (shapeThen (shapeThen (shapeThen staged step) discard) emit)
    simp only [shapeUnary,List.length_replicate]
    omega

private theorem shapeBridgeFirstStep (root : ℕ) (word : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step
      (shapeCfg (some .bridgeFirst) word (shapeUnary root) [] [] [] [] [] []) =
      some (shapeCfg (some (if word.head? = some shapeBoundary then .bridgeLast else .reject))
        word.tail (shapeUnary root) [] [] [] [] [] []) := by
  cases word with
  | nil => apply congrArg some; apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  | cons symbol rest =>
    cases symbol with
    | inl marker =>
      cases marker
      apply congrArg some
      apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
    | inr label =>
      have different : ¬ (some (Sum.inr label) : Option ShapeSymbol) = some shapeBoundary := by simp [shapeBoundary]
      simp only [List.head?_cons,different,ite_false]
      apply congrArg some
      apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem shapeBridgeLastStep (root : ℕ) (word : List ShapeSymbol) :
    steinerUnaryForestArcShapeMachine.step
      (shapeCfg (some .bridgeLast) word (shapeUnary root) [] [] [] [] [] []) =
      some (shapeCfg (some (if word.isEmpty then .emitChild false else .reject))
        word.tail (shapeUnary root) [] [] [] [] [] []) := by
  cases word <;> apply congrArg some <;> apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem shapeHistory_nil (history : List ℕ) : shapeHistory history = [] ↔ history = [] := by
  cases history with
  | nil => simp [shapeHistory,encodeSteinerUnaryHistoryLabels]
  | cons key tail =>
    simp only [shapeHistory,encodeSteinerUnaryHistoryLabels,List.map_eq_nil_iff,List.append_eq_nil_iff,List.cons_ne_nil,
      and_false]

private noncomputable def shapeBridgeRun (root : ℕ) (first second : List ℕ) :
    let P := shapeHistory first
    let C := shapeHistory second
    let answer := encodeSteinerUnaryForestArcPath (steinerForestArcHeaderPath ⟨.bridge,root,first,second⟩)
    ShapeRun (shapeCfg (some .bridgeFirst) (P++shapeBoundary::C) (shapeUnary root) [] [] [] [] [] [])
      (shapeCfg none [] [] [] [] [] [] [] answer) (root+P.length+C.length+5) := by
  let P := shapeHistory first
  let C := shapeHistory second
  let answer := encodeSteinerUnaryForestArcPath (steinerForestArcHeaderPath ⟨.bridge,root,first,second⟩)
  change ShapeRun (shapeCfg (some .bridgeFirst) (P++shapeBoundary::C) (shapeUnary root) [] [] [] [] [] [])
    (shapeCfg none [] [] [] [] [] [] [] answer) (root+P.length+C.length+5)
  have start := shapeOne (shapeBridgeFirstStep root (P++shapeBoundary::C))
  cases p : P with
  | nil =>
    have noFirst : first = [] := (shapeHistory_nil first).mp p
    rw [p] at start
    change ShapeRun (shapeCfg (some .bridgeFirst) (shapeBoundary::C) (shapeUnary root) [] [] [] [] [] [])
      (shapeCfg (some .bridgeLast) C (shapeUnary root) [] [] [] [] [] []) 1 at start
    have next := shapeOne (shapeBridgeLastStep root C)
    cases c : C with
    | nil =>
      have noSecond : second = [] := (shapeHistory_nil second).mp c
      rw [c] at start next
      have emit := shapeEmit false root []
      have code := shapePathWord_encode false root []
      change shapePathWord false root [] = encodeSteinerUnaryForestArcPath (some (false,root,[])) at code
      rw [code] at emit
      have output : answer = encodeSteinerUnaryForestArcPath (some (false,root,[])) := by
        simp [answer,steinerForestArcHeaderPath,noFirst,noSecond]
      rw [output]
      apply shapeWithin (shapeThen (shapeThen start next) emit)
      simp only [List.length_nil]
      omega
    | cons mark rest =>
      have live : second ≠ [] := by
        intro empty
        have none := (shapeHistory_nil second).mpr empty
        change C = [] at none
        rw [c] at none
        contradiction
      rw [c] at start next
      change ShapeRun (shapeCfg (some .bridgeLast) (mark::rest) (shapeUnary root) [] [] [] [] [] [])
        (shapeCfg (some .reject) rest (shapeUnary root) [] [] [] [] [] []) 1 at next
      have output : answer = [shapeBoundary] := by
        simp [answer,steinerForestArcHeaderPath,noFirst,live,encodeSteinerUnaryForestArcPath]
      rw [output]
      have clean := shapeReject rest (shapeUnary root) [] [] [] [] [] []
      apply shapeWithin (shapeThen (shapeThen start next) clean)
      simp only [List.length_cons,shapeUnary,List.length_replicate,List.length_nil]
      omega
  | cons mark rest =>
    have live : first ≠ [] := by
      intro empty
      have none := (shapeHistory_nil first).mpr empty
      change P = [] at none
      rw [p] at none
      contradiction
    have different : mark ≠ shapeBoundary := shapeHistoryInner first (by
      change mark ∈ P
      rw [p]
      exact List.mem_cons_self)
    rw [p] at start
    simp only [List.cons_append,List.head?_cons,Option.some.injEq,different,ite_false,List.tail_cons] at start
    have output : answer = [shapeBoundary] := by
      simp [answer,steinerForestArcHeaderPath,live,encodeSteinerUnaryForestArcPath]
    rw [output]
    have clean := shapeReject (rest++shapeBoundary::C) (shapeUnary root) [] [] [] [] [] []
    apply shapeWithin (shapeThen start clean)
    simp only [List.length_cons,List.length_append,shapeUnary,List.length_replicate,List.length_nil]
    omega

private theorem shapeHeaderWord (kind : SteinerForestArcKind) (root : ℕ) (first second : List ℕ) :
    encodeSteinerUnaryForestArcHeaderAnswer (some ⟨kind,root,first,second⟩) =
      shapeKindMark kind::(shapeUnary root++shapeEnd::(shapeHistory first++shapeBoundary::shapeHistory second)) := by
  cases kind <;> rfl

private theorem shapeHeaderLength (kind : SteinerForestArcKind) (root : ℕ) (first second : List ℕ) :
    (encodeSteinerUnaryForestArcHeaderAnswer (some ⟨kind,root,first,second⟩)).length =
      root+(shapeHistory first).length+(shapeHistory second).length+3 := by
  rw [shapeHeaderWord]
  simp only [shapeUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem shapePathLength (outward : Bool) (root : ℕ) (history : List ℕ) :
    (encodeSteinerUnaryForestArcPath (some (outward,root,history))).length = root+(shapeHistory history).length+2 := by
  rw [← shapePathWord_encode]
  simp only [shapePathWord,shapeUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem shapeTreePathLength (outward : Bool) (root : ℕ) (parent child : List ℕ) :
    (encodeSteinerUnaryForestArcPath ((steinerHistoryChildLabel parent child).map fun _ => (outward,root,child))).length ≤
      root+(shapeHistory parent).length+(shapeHistory child).length+3 := by
  cases steinerHistoryChildLabel parent child with
  | none =>
    simp only [Option.map_none,encodeSteinerUnaryForestArcPath,List.length_cons,List.length_nil]
    omega
  | some label =>
    simp only [Option.map_some,shapePathLength]
    omega

/-- The accepted path or rejection marker fits inside the supplied header. -/
theorem steinerUnaryForestArcShapeAnswer_length_le (header : Option SteinerForestArcHeader) :
    (steinerUnaryForestArcShapeAnswer header).length ≤ (encodeSteinerUnaryForestArcHeaderAnswer header).length := by
  cases header with
  | none => exact le_rfl
  | some fields =>
    rcases fields with ⟨kind,root,first,second⟩
    rw [shapeHeaderLength]
    simp only [steinerUnaryForestArcShapeAnswer,Option.bind_some]
    cases kind with
    | inward => exact shapeTreePathLength false root first second
    | outward => exact shapeTreePathLength true root first second
    | bridge =>
      change (encodeSteinerUnaryForestArcPath
        (if first = [] ∧ second = [] then some (false,root,[]) else none)).length ≤ _
      split
      · rw [shapePathLength]
        change root+0+2 ≤ _
        omega
      · simp only [encodeSteinerUnaryForestArcPath,List.length_cons,List.length_nil]
        omega

private theorem shapeInit (word : List ShapeSymbol) :
    initList steinerUnaryForestArcShapeMachine word = shapeCfg (some .kind) word [] [] [] [] [] [] [] := by
  apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem shapeDone (word : List ShapeSymbol) :
    haltList steinerUnaryForestArcShapeMachine word = shapeCfg none [] [] [] [] [] [] [] word := by
  apply shapeCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private noncomputable def shapeReadHeader (kind : SteinerForestArcKind) (root : ℕ) (first second : List ℕ) :
    let pending := shapeHistory first++shapeBoundary::shapeHistory second
    ShapeRun (shapeCfg (some .kind) (encodeSteinerUnaryForestArcHeaderAnswer (some ⟨kind,root,first,second⟩))
        [] [] [] [] [] [] [])
      (shapeCfg (some (shapeAfterRoot kind)) pending (shapeUnary root) [] [] [] [] [] []) (root+2) := by
  let pending := shapeHistory first++shapeBoundary::shapeHistory second
  have start := shapeOne (shapeKindStep kind (shapeUnary root++shapeEnd::pending))
  have rootData := shapeReadRoot kind root pending
  rw [shapeHeaderWord]
  exact shapeWithin (shapeThen start rootData) (by omega)

/-- The native shape stage returns the exact path in linear time, including both rejection branches. -/
noncomputable def steinerUnaryForestArcShapeMachine_run (header : Option SteinerForestArcHeader) :
    let word := encodeSteinerUnaryForestArcHeaderAnswer header
    TM2OutputsInTime steinerUnaryForestArcShapeMachine word (some (steinerUnaryForestArcShapeAnswer header))
      (8*word.length+12) := by
  change ShapeRun (initList _ _) (haltList _ _) _
  rw [shapeInit,shapeDone]
  cases header with
  | none =>
    have rejected := shapeReject [] [] [] [] [] [] [] []
    exact shapeWithin (shapeThen (shapeOne shapeKindReject) rejected) (by decide)
  | some fields =>
    rcases fields with ⟨kind,root,first,second⟩
    have start := shapeReadHeader kind root first second
    rw [shapeHeaderLength]
    cases kind with
    | inward =>
      apply shapeWithin (shapeThen start (shapeTreeRun false root first second))
      omega
    | outward =>
      apply shapeWithin (shapeThen start (shapeTreeRun true root first second))
      omega
    | bridge =>
      apply shapeWithin (shapeThen start (shapeBridgeRun root first second))
      omega

/-- The native shape check directly consumes the output of the native header stage. -/
noncomputable def steinerUnaryForestArcShapeMachine_run_fields (left right : SteinerForestRankFields) :
    let word := steinerUnaryForestArcHeaderAnswer (left,right)
    TM2OutputsInTime steinerUnaryForestArcShapeMachine word
      (some (encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right))) (8*word.length+12) :=
  steinerUnaryForestArcShapeMachine_run (steinerForestArcHeader left right)

/-- Validation and path retention use a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestArcShapeMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestArcHeaderAnswer id steinerUnaryForestArcShapeAnswer where
  tm := steinerUnaryForestArcShapeMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*Polynomial.X+Polynomial.C 12
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestArcShapeMachine_run input

end OnlineReachabilityPreservers
