import OnlineReachabilityPreservers.SteinerUnaryForestIntrinsicCapacities

/-! Derive the ceiling and supply for rounding from the existing weighted boot program. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundingControlsSymbol := SteinerWeightedBootSymbol

/-- The boot control branch carries the binary ceiling and unary supply fields. -/
def steinerWeightedRoundingControlSymbol (value : Option Bool) : RoundingControlsSymbol := .inr (.inr value)

/-- Read the existing control branch while keeping the price and state words separate. -/
def steinerWeightedReadRoundingControl : RoundingControlsSymbol → Option (Option Bool)
  | .inr (.inr value) => some value
  | _ => none

theorem steinerWeightedReadRoundingControl_symbol (value : Option Bool) :
    steinerWeightedReadRoundingControl (steinerWeightedRoundingControlSymbol value) = some value := rfl

/-- Give the low-first ceiling, its marker and the exact unary rounding scale. -/
def encodeSteinerUnaryWeightedRoundingControls (scale : ℕ) : List RoundingControlsSymbol :=
  (scale.bits.map some ++ none :: encodeSteinerUnaryWeightedControls scale).map steinerWeightedRoundingControlSymbol

/-- The paid prices determine both rounding controls through the same scale. -/
def steinerUnaryWeightedRoundingControlsAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List RoundingControlsSymbol :=
  encodeSteinerUnaryWeightedRoundingControls (max 1 (steinerWeightedPriceTotal prices))

/-- On the original forest price word, the native controls use the exact paper scale. -/
theorem steinerUnaryWeightedRoundingControlsAnswer_forestScale {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    steinerUnaryWeightedRoundingControlsAnswer (steinerUnaryWeightedForestInput G h requests).prices =
      encodeSteinerUnaryWeightedRoundingControls (forestScale G h) := by
  unfold steinerUnaryWeightedRoundingControlsAnswer
  rw [steinerForestScale_eq_priceTotal G h requests]

private def roundingControlsFuel (total : ℕ) : List RoundingControlsSymbol :=
  (encodeSteinerUnaryWeightedControls (steinerThinLoadFuel total)).map steinerWeightedRoundingControlSymbol
private def roundingControlsState {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List RoundingControlsSymbol :=
  (encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)).map fun value => .inr (.inl value)
private def roundingControlsFuelEnd := steinerWeightedRoundingControlSymbol none
private def roundingControlsBoundary : RoundingControlsSymbol := .inl ()

private theorem roundingControlsBootShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    steinerUnaryWeightedBootAnswer prices = roundingControlsFuel (steinerWeightedPriceTotal prices) ++ roundingControlsFuelEnd ::
      (steinerUnaryWeightedRoundingControlsAnswer prices ++ roundingControlsBoundary :: roundingControlsState prices) := by
  simp only [steinerUnaryWeightedBootAnswer,steinerUnaryWeightedControlsAnswer,steinerUnaryWeightedRoundingControlsAnswer,
    encodeSteinerUnaryWeightedRoundingControls,roundingControlsFuel,roundingControlsState,roundingControlsFuelEnd,
    roundingControlsBoundary,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  rfl

private abbrev RoundingControlsBoot := steinerUnaryWeightedBootMachine
private instance : Fintype RoundingControlsBoot.Λ := RoundingControlsBoot.ΛFin
private instance : Fintype RoundingControlsBoot.σ := RoundingControlsBoot.σFin
private instance : DecidableEq RoundingControlsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ ((Option Bool ⊕ (Bool × Bool)) ⊕ Option Bool)))

private inductive RoundingControlsDrop where
  | fuel | table
  deriving DecidableEq

private instance : Fintype RoundingControlsDrop where
  elems := {.fuel,.table}
  complete := by intro part; cases part <;> simp

private inductive RoundingControlsLabel where
  | boot (state : RoundingControlsBoot.Λ) | drop (part : RoundingControlsDrop) | keep | restore
  deriving Fintype

private abbrev RoundingControlsRegister := Option RoundingControlsSymbol × RoundingControlsBoot.σ
private abbrev RoundingControlsTapes := Fin 17 → List RoundingControlsSymbol
private abbrev RoundingControlsCode := StackMachineTag.Program (Fin 17) RoundingControlsSymbol RoundingControlsLabel RoundingControlsRegister

private def roundingControlsRegister (seen : Option RoundingControlsSymbol) : RoundingControlsRegister := (seen,RoundingControlsBoot.initialState)
private def roundingControlsInitial := roundingControlsRegister none
private def roundingControlsSlots : Fin 15 ↪ Fin 17 := Fin.castLEEmb (by decide)

private def roundingControlsBootTag : StackMachineTag RoundingControlsSymbol RoundingControlsSymbol
    RoundingControlsBoot.Λ RoundingControlsLabel RoundingControlsBoot.σ RoundingControlsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .boot
  writeRegister state := (none,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundingControlsDropBoundary : RoundingControlsDrop → Option RoundingControlsSymbol
  | .fuel => some roundingControlsFuelEnd
  | .table => none
private def roundingControlsAfterDrop : RoundingControlsDrop → RoundingControlsLabel
  | .fuel => .keep
  | .table => .restore
private def roundingControlsDiscard (part : RoundingControlsDrop) : Option RoundingControlsSymbol → Bool
  | none => false
  | some value => decide (some value ≠ roundingControlsDropBoundary part)

private def roundingControlsMove (source target : Fin 17) (apart : source ≠ target) (delimiter : Option RoundingControlsSymbol)
    (again : RoundingControlsLabel) (after : Option RoundingControlsLabel) :
    StackPrefixMove (Fin 17) RoundingControlsSymbol RoundingControlsLabel RoundingControlsRegister where
  source := source
  destination := target
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := after
  initial := roundingControlsInitial
  record := roundingControlsRegister
  read := Prod.fst
  read_record _ := rfl

private def roundingControlsKeep := roundingControlsMove 14 15 (by decide) (some roundingControlsBoundary) .keep (some (.drop .table))
private def roundingControlsRestore := roundingControlsMove 15 16 (by decide) none .restore none

private def roundingControlsNext (label : RoundingControlsLabel) : RoundingControlsCode :=
  load (fun _ => roundingControlsInitial) (goto fun _ => label)

private def roundingControlsProgram : RoundingControlsLabel → RoundingControlsCode
  | .boot state => StackIndexEmbedding.statement roundingControlsSlots
    (roundingControlsBootTag.returningStatement (.drop .fuel) (RoundingControlsBoot.m state))
  | .drop part => pop 14 (fun _ seen => roundingControlsRegister seen) <|
    branch (fun register => roundingControlsDiscard part register.1)
      (roundingControlsNext (.drop part)) (roundingControlsNext (roundingControlsAfterDrop part))
  | .keep => roundingControlsKeep.code
  | .restore => roundingControlsRestore.code

/-- Boot the given unary price word and retain its exact ceiling and supply. -/
abbrev steinerUnaryWeightedRoundingControlsMachine : FinTM2 where
  K := Fin 17
  k₀ := 4
  k₁ := 16
  Γ _ := RoundingControlsSymbol
  Λ := RoundingControlsLabel
  σ := RoundingControlsRegister
  m := roundingControlsProgram
  main := .boot RoundingControlsBoot.main
  initialState := roundingControlsInitial

private def roundingControlsEmpty : RoundingControlsTapes := fun _ => []
private def roundingControlsAt (slot : Fin 17) (word : List RoundingControlsSymbol) : RoundingControlsTapes :=
  Function.update roundingControlsEmpty slot word
private def roundingControlsTapes (input archive output : List RoundingControlsSymbol) : RoundingControlsTapes :=
  fun slot => if slot = 14 then input else if slot = 15 then archive else if slot = 16 then output else []

private theorem roundingControlsUpdateInput (input archive output word : List RoundingControlsSymbol) :
    Function.update (roundingControlsTapes input archive output) 14 word = roundingControlsTapes word archive output := by
  funext slot
  by_cases here : slot = 14
  · subst slot; simp [roundingControlsTapes]
  · simp [roundingControlsTapes,Function.update_of_ne,here]

private theorem roundingControlsUpdateArchive (input archive output word : List RoundingControlsSymbol) :
    Function.update (roundingControlsTapes input archive output) 15 word = roundingControlsTapes input word output := by
  funext slot
  by_cases here : slot = 15
  · subst slot; rfl
  · simp [roundingControlsTapes,Function.update_of_ne,here]

private theorem roundingControlsUpdateOutput (input archive output word : List RoundingControlsSymbol) :
    Function.update (roundingControlsTapes input archive output) 16 word = roundingControlsTapes input archive word := by
  funext slot
  by_cases here : slot = 16
  · subst slot; rfl
  · simp [roundingControlsTapes,Function.update_of_ne,here]

private def roundingControlsCfg (label : Option RoundingControlsLabel) (tapes : RoundingControlsTapes) :
    steinerUnaryWeightedRoundingControlsMachine.Cfg := ⟨label,roundingControlsInitial,tapes⟩
private abbrev RoundingControlsRun (a b : steinerUnaryWeightedRoundingControlsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryWeightedRoundingControlsMachine.step a (some b) clock

private def roundingControlsOne {a b : steinerUnaryWeightedRoundingControlsMachine.Cfg}
    (transition : steinerUnaryWeightedRoundingControlsMachine.step a = some b) : RoundingControlsRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def roundingControlsThen {a b c : steinerUnaryWeightedRoundingControlsMachine.Cfg} {x y : ℕ}
    (first : RoundingControlsRun a b x) (last : RoundingControlsRun b c y) : RoundingControlsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private noncomputable def roundingControlsBootRun {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let input := encodeSteinerUnaryWeightedBoot prices
    let output := steinerUnaryWeightedBootAnswer prices
    RoundingControlsRun (roundingControlsCfg (some (.boot RoundingControlsBoot.main)) (roundingControlsAt 4 input))
      (roundingControlsCfg (some (.drop .fuel)) (roundingControlsTapes output [] []))
      (steinerUnaryWeightedBootMachine_polytime.time.eval input.length) := by
  let input := encodeSteinerUnaryWeightedBoot prices
  let output := steinerUnaryWeightedBootAnswer prices
  have child : TM2OutputsInTime RoundingControlsBoot input (some output) (steinerUnaryWeightedBootMachine_polytime.time.eval input.length) := by
    have run := steinerUnaryWeightedBootMachine_polytime.outputsFun ⟨n,prices⟩
    change TM2OutputsInTime RoundingControlsBoot (input.map id) (some (output.map id))
      (steinerUnaryWeightedBootMachine_polytime.time.eval input.length) at run
    simpa only [List.map_id_fun,id_eq] using run
  have vacant (slot : Fin 15) : roundingControlsEmpty (roundingControlsSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton roundingControlsSlots roundingControlsBootTag (.drop .fuel)
    roundingControlsEmpty vacant rfl (initList RoundingControlsBoot input) 4 input (.boot RoundingControlsBoot.main)
    roundingControlsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton roundingControlsSlots roundingControlsBootTag (.drop .fuel)
    roundingControlsEmpty vacant rfl (haltList RoundingControlsBoot output) 14 output (.drop .fuel)
    roundingControlsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundingControlsSlots roundingControlsBootTag (.drop .fuel) roundingControlsEmpty
    (base := RoundingControlsBoot.m) (host := roundingControlsProgram) (fun _ => rfl) child
  rw [first,last] at run
  have outputTapes : Function.update roundingControlsEmpty (roundingControlsSlots 14) output = roundingControlsTapes output [] [] := by
    funext slot
    by_cases here : slot = 14
    · subst slot; rfl
    · simp [roundingControlsTapes,roundingControlsSlots,Function.update_of_ne,roundingControlsEmpty,here]
  rw [outputTapes] at run
  exact run

private def roundingControlsDropRun (part : RoundingControlsDrop) (word boundary archive : List RoundingControlsSymbol)
    (allowed : ∀ value ∈ word, roundingControlsDiscard part (some value) = true)
    (stop : roundingControlsDiscard part boundary.head? = false) :
    RoundingControlsRun (roundingControlsCfg (some (.drop part)) (roundingControlsTapes (word++boundary) archive []))
      (roundingControlsCfg (some (roundingControlsAfterDrop part)) (roundingControlsTapes boundary.tail archive [])) (word.length+1) := by
  induction word with
  | nil =>
    apply roundingControlsOne
    change some (TM2.stepAux (roundingControlsProgram (.drop part)) roundingControlsInitial (roundingControlsTapes boundary archive [])) = _
    have input : roundingControlsTapes boundary archive [] 14 = boundary := rfl
    simp only [roundingControlsProgram,TM2.stepAux,input,roundingControlsRegister,stop,Bool.cond_false,
      roundingControlsNext,roundingControlsUpdateInput]
    rfl
  | cons symbol word ih =>
    have one : RoundingControlsRun (roundingControlsCfg (some (.drop part)) (roundingControlsTapes ((symbol::word)++boundary) archive []))
        (roundingControlsCfg (some (.drop part)) (roundingControlsTapes (word++boundary) archive [])) 1 := by
      apply roundingControlsOne
      change some (TM2.stepAux (roundingControlsProgram (.drop part)) roundingControlsInitial
        (roundingControlsTapes (symbol::(word++boundary)) archive [])) = _
      have input : roundingControlsTapes (symbol::(word++boundary)) archive [] 14 = symbol::(word++boundary) := rfl
      have use := allowed symbol List.mem_cons_self
      simp only [roundingControlsProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,roundingControlsRegister,use,Bool.cond_true,
        roundingControlsNext,roundingControlsUpdateInput]
      rfl
    have more := ih (fun value present => allowed value (List.mem_cons_of_mem _ present))
    simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using roundingControlsThen one more

private def roundingControlsKeepRun (scale : ℕ) (table : List RoundingControlsSymbol) :
    let word := encodeSteinerUnaryWeightedRoundingControls scale
    RoundingControlsRun (roundingControlsCfg (some .keep) (roundingControlsTapes (word++roundingControlsBoundary::table) [] []))
      (roundingControlsCfg (some (.drop .table)) (roundingControlsTapes table word.reverse [])) (word.length+1) := by
  let word := encodeSteinerUnaryWeightedRoundingControls scale
  let tapes := roundingControlsTapes (word++roundingControlsBoundary::table) [] []
  have allowed (symbol : RoundingControlsSymbol) (present : symbol ∈ word) : roundingControlsKeep.accept (some symbol) = true := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := roundingControlsKeep.run (host := roundingControlsProgram) rfl word (roundingControlsBoundary::table) tapes rfl allowed rfl
  have empty : tapes 15 = [] := rfl
  have moved : roundingControlsKeep.afterTapes word (roundingControlsBoundary::table) tapes = roundingControlsTapes table word.reverse [] := by
    change Function.update (Function.update tapes (15 : Fin 17) ([]++word.reverse++tapes 15)) 14 table = _
    rw [empty,List.nil_append,List.append_nil]
    unfold tapes
    rw [roundingControlsUpdateArchive,roundingControlsUpdateInput]
  rw [moved] at run
  exact run

private def roundingControlsFinish (word : List RoundingControlsSymbol) :
    RoundingControlsRun (roundingControlsCfg (some .restore) (roundingControlsTapes [] word.reverse []))
      (haltList steinerUnaryWeightedRoundingControlsMachine word) (word.length+1) := by
  let tapes := roundingControlsTapes [] word.reverse []
  have result := roundingControlsRestore.runAll (host := roundingControlsProgram) rfl word.reverse tapes rfl rfl
  have empty : tapes 16 = [] := rfl
  have moved : roundingControlsRestore.afterTapes word.reverse [] tapes = roundingControlsTapes [] [] word := by
    change Function.update (Function.update tapes (16 : Fin 17) ([]++word.reverse.reverse++tapes 16)) 15 [] = _
    rw [empty,List.nil_append,List.append_nil,List.reverse_reverse]
    unfold tapes
    rw [roundingControlsUpdateOutput,roundingControlsUpdateArchive]
  rw [moved,List.length_reverse] at result
  have final : roundingControlsCfg none (roundingControlsTapes [] [] word) = haltList steinerUnaryWeightedRoundingControlsMachine word := by
    apply congrArg (TM2.Cfg.mk none roundingControlsInitial)
    funext slot
    fin_cases slot <;> rfl
  change RoundingControlsRun (roundingControlsCfg (some .restore) tapes) (roundingControlsCfg none (roundingControlsTapes [] [] word)) _ at result
  rw [final] at result
  exact result

/-- The selected controls are bounded by the existing boot result size. -/
theorem steinerUnaryWeightedRoundingControlsAnswer_length_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let X := (encodeSteinerUnaryWeightedBoot prices).length
    (steinerUnaryWeightedRoundingControlsAnswer prices).length ≤ X^2+5*X+6 := by
  have upper := steinerUnaryWeightedBootAnswer_length_le prices
  rw [roundingControlsBootShape] at upper
  simp only [List.length_append,List.length_cons] at upper
  omega

/-- Pay the native boot clock and two linear scans of its bounded result. -/
noncomputable def steinerUnaryWeightedRoundingControlsClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryWeightedBootMachine_polytime.time+Polynomial.C 2*(X^2+Polynomial.C 5*X+Polynomial.C 6)+Polynomial.C 2

/-- The selected scale and ceiling are both produced by one native computation on the price word. -/
noncomputable def steinerUnaryWeightedRoundingControlsMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let raw := encodeSteinerUnaryWeightedBoot prices
    TM2OutputsInTime steinerUnaryWeightedRoundingControlsMachine raw (some (steinerUnaryWeightedRoundingControlsAnswer prices))
      (steinerUnaryWeightedRoundingControlsClock.eval raw.length) := by
  let raw := encodeSteinerUnaryWeightedBoot prices
  let total := steinerWeightedPriceTotal prices
  let scale := max 1 total
  let controls := steinerUnaryWeightedRoundingControlsAnswer prices
  let fuel := roundingControlsFuel total
  let table := roundingControlsState prices
  have boot := roundingControlsBootRun prices
  change RoundingControlsRun _ (roundingControlsCfg (some (.drop .fuel))
    (roundingControlsTapes (steinerUnaryWeightedBootAnswer prices) [] [])) _ at boot
  rw [roundingControlsBootShape] at boot
  have allowed (symbol : RoundingControlsSymbol) (present : symbol ∈ fuel) : roundingControlsDiscard .fuel (some symbol) = true := by
    obtain ⟨value,member,rfl⟩ := List.mem_map.mp present
    have same : value = some true := List.eq_of_mem_replicate member
    rw [same]
    rfl
  have skipFuel := roundingControlsDropRun .fuel fuel (roundingControlsFuelEnd::(controls++roundingControlsBoundary::table)) [] allowed rfl
  have keep := roundingControlsKeepRun scale table
  have clean (value : RoundingControlsSymbol) : roundingControlsDiscard .table (some value) = true := by
    simp [roundingControlsDiscard,roundingControlsDropBoundary]
  have skipTable := roundingControlsDropRun .table table [] controls.reverse (fun value _ => clean value) rfl
  simp only [List.append_nil,List.tail_nil,roundingControlsAfterDrop] at skipTable
  have finish := roundingControlsFinish controls
  have all := roundingControlsThen (roundingControlsThen (roundingControlsThen (roundingControlsThen boot skipFuel) keep) skipTable) finish
  have initial : initList steinerUnaryWeightedRoundingControlsMachine raw =
      roundingControlsCfg (some (.boot RoundingControlsBoot.main)) (roundingControlsAt 4 raw) := by
    apply congrArg (TM2.Cfg.mk (some (RoundingControlsLabel.boot RoundingControlsBoot.main)) roundingControlsInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryWeightedRoundingControlsMachine raw) _ _
  rw [initial]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  let X := raw.length
  have size := steinerUnaryWeightedBootAnswer_length_le prices
  rw [roundingControlsBootShape] at size
  simp only [List.length_append,List.length_cons] at size
  change fuel.length+((controls.length+(table.length+1))+1) ≤ X^2+5*X+6 at size
  change steinerUnaryWeightedBootMachine_polytime.time.eval X+(fuel.length+1)+(controls.length+1)+(table.length+1)+(controls.length+1) ≤
    steinerUnaryWeightedRoundingControlsClock.eval X
  simp only [steinerUnaryWeightedRoundingControlsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- A uniform polynomial bounds the native control extraction from the unary prices. -/
noncomputable def steinerUnaryWeightedRoundingControlsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) => encodeSteinerUnaryWeightedBoot input.2)
      id (fun input => steinerUnaryWeightedRoundingControlsAnswer input.2) where
  tm := steinerUnaryWeightedRoundingControlsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedRoundingControlsClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryWeightedRoundingControlsMachine_run input.2

end OnlineReachabilityPreservers
