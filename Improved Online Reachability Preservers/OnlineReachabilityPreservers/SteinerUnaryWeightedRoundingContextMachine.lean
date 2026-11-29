import OnlineReachabilityPreservers.SteinerUnaryForestCapacityStartupFieldsMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedRoundingControlsMachine

/-! Serialize the counted size, permanent free links, and native controls as one capacity context. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The startup wire and the signed capacity input occupy different branches. -/
abbrev SteinerWeightedRoundingContextSymbol := SteinerForestWeightedStartupSymbol ⊕ SteinerWeightedCapacityTableSymbol
private abbrev RoundingContextSymbol := SteinerWeightedRoundingContextSymbol

private def roundingContextStartup (value : Option Bool) : RoundingContextSymbol :=
  .inl (steinerForestCapacityStartupFreeSymbol (.inr value))
private def roundingContextInputMark : RoundingContextSymbol := .inl (steinerForestCapacityStartupFreeSymbol (.inl ()))
private def roundingContextBoot (value : SteinerWeightedBootSymbol) : RoundingContextSymbol :=
  .inl (steinerForestCapacityStartupBootSymbol value)

/-- The prepared native fields are the unary size, the free key word, and both scale fields. -/
def encodeSteinerUnaryWeightedRoundingContext {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) : List RoundingContextSymbol :=
  (encodeSteinerUnaryArcEnumerationInput n).map roundingContextStartup ++ roundingContextInputMark ::
    ((encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map roundingContextStartup ++ roundingContextInputMark ::
      (encodeSteinerUnaryWeightedRoundingControls scale).map roundingContextBoot)

/-- The wire prefix contains the vertex header, the shared context and the table delimiter. -/
def steinerUnaryWeightedRoundingContextAnswer {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    List SteinerWeightedCapacityTableSymbol :=
  encodeSteinerUnaryWeightedCapacityVertexHeader n ++ Sum.inl () ::
    ((encodeSteinerUnaryWeightedCapacityContext free scale.bits scale).map Sum.inr ++ [Sum.inl ()])

/-- Appending the extracted stored rows is the entire native capacity input. -/
theorem encodeSteinerUnaryWeightedStoredCapacities_context {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryWeightedStoredCapacities free scale.bits scale rows =
      steinerUnaryWeightedRoundingContextAnswer free scale ++ steinerUnaryForestWeightedFinalTableAnswer rows := by
  rw [encodeSteinerUnaryWeightedStoredCapacities_finalTable,steinerUnaryWeightedRoundingContextAnswer]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

private inductive RoundingContextField where
  | size | free | ceiling | supply
  deriving DecidableEq

private instance : Fintype RoundingContextField where
  elems := {.size,.free,.ceiling,.supply}
  complete := by intro field; cases field <;> simp

private def roundingContextFeed (field : RoundingContextField) (value : Option Bool) : RoundingContextSymbol :=
  match field with
  | .size | .free => roundingContextStartup value
  | .ceiling | .supply => roundingContextBoot (steinerWeightedRoundingControlSymbol value)

private def roundingContextRead (field : RoundingContextField) (seen : Option RoundingContextSymbol) : Option (Option Bool) :=
  let start := seen.bind Sum.getLeft?
  match field with
  | .size | .free => (start.bind steinerForestCapacityStartupReadFree).bind Sum.getRight?
  | .ceiling => ((start.bind steinerForestCapacityStartupReadBoot).bind steinerWeightedReadRoundingControl).bind (·.map some)
  | .supply => (start.bind steinerForestCapacityStartupReadBoot).bind steinerWeightedReadRoundingControl

private def roundingContextGraph (value : SteinerGraphSeedStartSymbol) : RoundingContextSymbol := .inr (.inr value)
private def roundingContextValue (value : Option Bool) : RoundingContextSymbol := roundingContextGraph (steinerGraphSeedWordSymbol value)
private def roundingContextCell : RoundingContextSymbol := roundingContextGraph (steinerWeightedCapacityFrameSymbol (.inr (false,false)))
private def roundingContextState : RoundingContextSymbol := roundingContextGraph (steinerWeightedCapacityFrameSymbol (.inr (true,true)))
private def roundingContextTableMark : RoundingContextSymbol := .inr (.inl ())

private def roundingContextMarks : RoundingContextField → List RoundingContextSymbol
  | .size => [roundingContextValue none,roundingContextTableMark]
  | .free => [roundingContextCell]
  | .ceiling => [roundingContextCell,roundingContextGraph (.inl ())]
  | .supply => [roundingContextState,roundingContextTableMark]

private theorem roundingContextInputShape {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    let count := encodeSteinerUnaryArcEnumerationInput n
    let keys := encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)
    let ceil := scale.bits.map some
    let supply := encodeSteinerUnaryWeightedControls scale
    encodeSteinerUnaryWeightedRoundingContext free scale =
      count.map (roundingContextFeed .size) ++ roundingContextInputMark ::
        (keys.map (roundingContextFeed .free) ++ roundingContextInputMark ::
          (ceil.map (roundingContextFeed .ceiling) ++ roundingContextFeed .ceiling none :: supply.map (roundingContextFeed .supply))) := by
  simp only [encodeSteinerUnaryWeightedRoundingContext,encodeSteinerUnaryWeightedRoundingControls,List.map_append,List.map_cons,List.map_map]
  rfl

private theorem roundingContextOutputShape {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    let count := encodeSteinerUnaryArcEnumerationInput n
    let keys := encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)
    let ceil := scale.bits.map some
    let supply := encodeSteinerUnaryWeightedControls scale
    (steinerUnaryWeightedRoundingContextAnswer free scale).map Sum.inr =
      count.map roundingContextValue ++ roundingContextMarks .size ++ keys.map roundingContextValue ++ roundingContextMarks .free ++
        ceil.map roundingContextValue ++ roundingContextMarks .ceiling ++ supply.map roundingContextValue ++ roundingContextMarks .supply := by
  have header : encodeSteinerUnaryWeightedCapacityVertexHeader n =
      (encodeSteinerUnaryArcEnumerationInput n).map (fun symbol => Sum.inr (steinerGraphSeedWordSymbol symbol)) ++
        [Sum.inr (steinerGraphSeedWordSymbol none)] := by
    change ((List.replicate n (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]++[]).map Sum.inr) = _
    simp only [encodeSteinerUnaryArcEnumerationInput,List.append_nil,List.map_append,List.map_replicate,List.map_singleton]
  rw [steinerUnaryWeightedRoundingContextAnswer,header]
  simp only [encodeSteinerUnaryWeightedCapacityContext,encodeSteinerUnaryWeightedCapacityAttachments,encodeSteinerUnaryCutRowStream,
    encodeSteinerAlignmentWord,encodeSteinerUnaryWeightedControls,List.map_append,List.map_cons,List.map_map,List.map_replicate,
    List.map_nil,List.nil_append,List.cons_append,List.append_assoc,roundingContextMarks]
  rfl

private inductive RoundingContextLabel where
  | field (part : RoundingContextField) | restore
  deriving Fintype

private abbrev RoundingContextRegister := Option RoundingContextSymbol
private abbrev RoundingContextCode := StackMachineTag.Program (Fin 3) RoundingContextSymbol RoundingContextLabel RoundingContextRegister

private def roundingContextNextField : RoundingContextField → RoundingContextLabel
  | .size => .field .free
  | .free => .field .ceiling
  | .ceiling => .field .supply
  | .supply => .restore

private def roundingContextStamp : List RoundingContextSymbol → RoundingContextCode → RoundingContextCode
  | [], next => next
  | value::rest, next => push 1 (fun _ => value) (roundingContextStamp rest next)

private def roundingContextGoto (label : RoundingContextLabel) : RoundingContextCode := load (fun _ => none) (goto fun _ => label)

private def roundingContextRestore : StackPrefixMove (Fin 3) RoundingContextSymbol RoundingContextLabel RoundingContextRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private instance : DecidableEq RoundingContextSymbol :=
  @instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))

private def roundingContextProgram : RoundingContextLabel → RoundingContextCode
  | .field part => pop 0 (fun _ value => value) <|
    branch (fun seen => (roundingContextRead part seen).isSome)
      (push 1 (fun seen => roundingContextValue ((roundingContextRead part seen).getD none)) (roundingContextGoto (.field part)))
      (roundingContextStamp (roundingContextMarks part) (roundingContextGoto (roundingContextNextField part)))
  | .restore => roundingContextRestore.code

/-- Read each prepared native field once and restore the compact context prefix in order. -/
abbrev steinerUnaryWeightedRoundingContextMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := RoundingContextSymbol
  Λ := RoundingContextLabel
  σ := RoundingContextRegister
  m := roundingContextProgram
  main := .field .size
  initialState := none

private def roundingContextTapes (input archive output : List RoundingContextSymbol) : Fin 3 → List RoundingContextSymbol :=
  fun slot => if slot = 0 then input else if slot = 1 then archive else output

private theorem roundingContextUpdateInput (input archive output word : List RoundingContextSymbol) :
    Function.update (roundingContextTapes input archive output) 0 word = roundingContextTapes word archive output := by
  funext slot
  fin_cases slot <;> simp [roundingContextTapes,Function.update]

private theorem roundingContextUpdateArchive (input archive output word : List RoundingContextSymbol) :
    Function.update (roundingContextTapes input archive output) 1 word = roundingContextTapes input word output := by
  funext slot
  fin_cases slot <;> simp [roundingContextTapes,Function.update]

private theorem roundingContextUpdateOutput (input archive output word : List RoundingContextSymbol) :
    Function.update (roundingContextTapes input archive output) 2 word = roundingContextTapes input archive word := by
  funext slot
  fin_cases slot <;> simp [roundingContextTapes,Function.update]

private def roundingContextCfg (label : Option RoundingContextLabel) (input archive output : List RoundingContextSymbol) :
    steinerUnaryWeightedRoundingContextMachine.Cfg := ⟨label,none,roundingContextTapes input archive output⟩
private abbrev RoundingContextRun (a b : steinerUnaryWeightedRoundingContextMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryWeightedRoundingContextMachine.step a (some b) clock

private def roundingContextOne {a b : steinerUnaryWeightedRoundingContextMachine.Cfg}
    (transition : steinerUnaryWeightedRoundingContextMachine.step a = some b) : RoundingContextRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def roundingContextThen {a b c : steinerUnaryWeightedRoundingContextMachine.Cfg} {x y : ℕ}
    (first : RoundingContextRun a b x) (last : RoundingContextRun b c y) : RoundingContextRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem roundingContextStamp_run (values : List RoundingContextSymbol) (next : RoundingContextCode)
    (reg : RoundingContextRegister) (tapes : Fin 3 → List RoundingContextSymbol) :
    TM2.stepAux (roundingContextStamp values next) reg tapes =
      TM2.stepAux next reg (Function.update tapes 1 (values.reverse++tapes 1)) := by
  induction values generalizing tapes with
  | nil => simp only [roundingContextStamp,List.reverse_nil,List.nil_append,Function.update_eq_self]
  | cons value values ih =>
    rw [roundingContextStamp]
    change TM2.stepAux (roundingContextStamp values next) reg (Function.update tapes 1 (value::tapes 1)) = _
    rw [ih]
    simp only [Function.update_self,Function.update_idem,List.reverse_cons,List.append_assoc,List.singleton_append]

private def roundingContextFieldRun (part : RoundingContextField) (word : List (Option Bool))
    (boundary old : List RoundingContextSymbol)
    (allowed : ∀ value ∈ word, roundingContextRead part (some (roundingContextFeed part value)) = some value)
    (stop : roundingContextRead part boundary.head? = none) :
    RoundingContextRun (roundingContextCfg (some (.field part)) (word.map (roundingContextFeed part)++boundary) old [])
      (roundingContextCfg (some (roundingContextNextField part)) boundary.tail
        ((roundingContextMarks part).reverse++(word.map roundingContextValue).reverse++old) []) (word.length+1) := by
  induction word generalizing old with
  | nil =>
    apply roundingContextOne
    change some (TM2.stepAux (roundingContextProgram (.field part)) none (roundingContextTapes boundary old [])) = _
    have source : roundingContextTapes boundary old [] 0 = boundary := rfl
    have target : roundingContextTapes boundary.tail old [] 1 = old := rfl
    simp only [roundingContextProgram,TM2.stepAux,source,stop,Option.isSome_none,Bool.cond_false,roundingContextUpdateInput,
      roundingContextStamp_run,target,roundingContextUpdateArchive,roundingContextGoto,List.map_nil,List.reverse_nil,List.append_nil]
    rfl
  | cons value word ih =>
    have symbol := allowed value List.mem_cons_self
    have one : RoundingContextRun (roundingContextCfg (some (.field part)) ((value::word).map (roundingContextFeed part)++boundary) old [])
        (roundingContextCfg (some (.field part)) (word.map (roundingContextFeed part)++boundary) (roundingContextValue value::old) []) 1 := by
      apply roundingContextOne
      change some (TM2.stepAux (roundingContextProgram (.field part)) none
        (roundingContextTapes (roundingContextFeed part value::(word.map (roundingContextFeed part)++boundary)) old [])) = _
      have source : roundingContextTapes (roundingContextFeed part value::(word.map (roundingContextFeed part)++boundary)) old [] 0 =
          roundingContextFeed part value::(word.map (roundingContextFeed part)++boundary) := rfl
      have target : roundingContextTapes (word.map (roundingContextFeed part)++boundary) old [] 1 = old := rfl
      simp only [roundingContextProgram,TM2.stepAux,source,List.head?_cons,List.tail_cons,symbol,Option.isSome_some,Bool.cond_true,
        Option.getD_some,roundingContextUpdateInput,target,roundingContextUpdateArchive,roundingContextGoto]
      rfl
    have more := ih (roundingContextValue value::old) (fun symbol found => allowed symbol (List.mem_cons_of_mem _ found))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm,Nat.add_comm]
      using roundingContextThen one more

private def roundingContextFinish (word : List RoundingContextSymbol) :
    RoundingContextRun (roundingContextCfg (some .restore) [] word.reverse []) (roundingContextCfg none [] [] word) (word.length+1) := by
  have run := roundingContextRestore.runAll (host := roundingContextProgram) rfl word.reverse (roundingContextTapes [] word.reverse []) rfl rfl
  have empty : roundingContextTapes [] word.reverse [] 2 = [] := rfl
  change EvalsToInTime (TM2.step roundingContextProgram) ⟨some .restore,none,roundingContextTapes [] word.reverse []⟩
    (some ⟨none,none,roundingContextTapes [] [] word⟩) (word.length+1)
  simpa only [StackPrefixMove.afterTapes,roundingContextRestore,roundingContextUpdateOutput,roundingContextUpdateArchive,
    empty,List.tail_nil,List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse] using run

/-- The context has four more symbols than the three separated input fields. -/
theorem steinerUnaryWeightedRoundingContextAnswer_length {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    (steinerUnaryWeightedRoundingContextAnswer free scale).length = (encodeSteinerUnaryWeightedRoundingContext free scale).length+4 := by
  rw [← List.length_map (f := Sum.inr (α := SteinerForestWeightedStartupSymbol)),roundingContextOutputShape,roundingContextInputShape]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,roundingContextMarks]
  omega

/-- The native serializer preserves the two controls and the intrinsic key order in linear time. -/
def steinerUnaryWeightedRoundingContextMachine_run {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    let raw := encodeSteinerUnaryWeightedRoundingContext free scale
    TM2OutputsInTime steinerUnaryWeightedRoundingContextMachine raw
      (some ((steinerUnaryWeightedRoundingContextAnswer free scale).map Sum.inr)) (2*raw.length+6) := by
  let raw := encodeSteinerUnaryWeightedRoundingContext free scale
  let result := (steinerUnaryWeightedRoundingContextAnswer free scale).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let count := encodeSteinerUnaryArcEnumerationInput n
  let keys := encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)
  let ceil := scale.bits.map some
  let supply := encodeSteinerUnaryWeightedControls scale
  let V := supply.map (roundingContextFeed .supply)
  let C := ceil.map (roundingContextFeed .ceiling)++roundingContextFeed .ceiling none::V
  let K := keys.map (roundingContextFeed .free)++roundingContextInputMark::C
  let a := (roundingContextMarks .size).reverse++(count.map roundingContextValue).reverse
  let b := (roundingContextMarks .free).reverse++(keys.map roundingContextValue).reverse++a
  let c := (roundingContextMarks .ceiling).reverse++(ceil.map roundingContextValue).reverse++b
  have input : raw = count.map (roundingContextFeed .size)++roundingContextInputMark::K := roundingContextInputShape free scale
  have first := roundingContextFieldRun .size count (roundingContextInputMark::K) [] (fun _ _ => rfl) rfl
  rw [List.append_nil] at first
  have second := roundingContextFieldRun .free keys (roundingContextInputMark::C) a (fun _ _ => rfl) rfl
  have ceilClean (value : Option Bool) (present : value ∈ ceil) :
      roundingContextRead .ceiling (some (roundingContextFeed .ceiling value)) = some value := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
    rfl
  have third := roundingContextFieldRun .ceiling ceil (roundingContextFeed .ceiling none::V) b ceilClean rfl
  have fourth := roundingContextFieldRun .supply supply [] c (fun _ _ => rfl) rfl
  simp only [List.append_nil,List.tail_nil,roundingContextNextField] at fourth
  have reverse : (roundingContextMarks .supply).reverse++(supply.map roundingContextValue).reverse++c = result.reverse := by
    rw [show result = _ from roundingContextOutputShape free scale]
    simp only [a,b,c,List.reverse_append,List.append_assoc]
    rfl
  rw [reverse] at fourth
  have finish := roundingContextFinish result
  have run := roundingContextThen (roundingContextThen (roundingContextThen (roundingContextThen first second) third) fourth) finish
  have start : initList steinerUnaryWeightedRoundingContextMachine raw =
      roundingContextCfg (some (.field .size)) (count.map (roundingContextFeed .size)++roundingContextInputMark::K) [] [] := by
    rw [input]
    apply congrArg (TM2.Cfg.mk (some (RoundingContextLabel.field .size)) none)
    funext slot
    fin_cases slot <;> rfl
  have last : haltList steinerUnaryWeightedRoundingContextMachine result = roundingContextCfg none [] [] result := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryWeightedRoundingContextMachine raw) (some (haltList _ result)) _
  rw [start,last]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have outLength : result.length = raw.length+4 := by
    change ((steinerUnaryWeightedRoundingContextAnswer free scale).map _).length = _
    rw [List.length_map,steinerUnaryWeightedRoundingContextAnswer_length]
  change _ ≤ 2*raw.length+6
  rw [outLength,input]
  simp only [K,C,V,List.length_append,List.length_cons,List.length_map]
  omega

/-- The serializer uses one fixed linear polynomial for every typed context. -/
noncomputable def steinerUnaryWeightedRoundingContextMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × ℕ => encodeSteinerUnaryWeightedRoundingContext input.2.1 input.2.2)
      id (fun input => (steinerUnaryWeightedRoundingContextAnswer input.2.1 input.2.2).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → RoundingContextSymbol)) where
  tm := steinerUnaryWeightedRoundingContextMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 6
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryWeightedRoundingContextMachine_run input.2.1 input.2.2

end OnlineReachabilityPreservers
