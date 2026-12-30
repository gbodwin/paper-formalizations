import OnlineReachabilityPreservers.SteinerUnaryForestIntrinsicFreeMachine

/-! Extract the boot prices and the counted intrinsic mask from weighted forest startup. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CapacityStartupSymbol := SteinerForestWeightedStartupSymbol
private def capacityStartupMark : CapacityStartupSymbol := steinerForestWeightedStartupSymbol (.inl ())
private def capacityStartupField (value : Option Bool) : CapacityStartupSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol value)

/-- Keep the native boot machine's symbols in the startup price branch. -/
def steinerForestCapacityStartupBootSymbol (value : SteinerWeightedBootSymbol) : CapacityStartupSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceBootSymbol value)

/-- Read one native weighted boot symbol in the startup alphabet. -/
def steinerForestCapacityStartupReadBoot : CapacityStartupSymbol → Option SteinerWeightedBootSymbol
  | .inl (.inl (.inr (.inl value))) => some value
  | _ => none

theorem steinerForestCapacityStartupReadBoot_symbol (value : SteinerWeightedBootSymbol) :
    steinerForestCapacityStartupReadBoot (steinerForestCapacityStartupBootSymbol value) = some value := rfl

/-- Embed the counted mask using the same boundary and Boolean word symbols. -/
def steinerForestCapacityStartupFreeSymbol : SteinerForestArcHeaderSymbol → CapacityStartupSymbol
  | .inl () => capacityStartupMark
  | .inr value => capacityStartupField value

/-- Read an intrinsic selection word in the startup alphabet. -/
def steinerForestCapacityStartupReadFree : CapacityStartupSymbol → Option SteinerForestArcHeaderSymbol
  | .inl (.inl (.inl ())) => some (.inl ())
  | .inl (.inl (.inr (.inl (.inr (.inr value))))) => some (.inr value)
  | _ => none

theorem steinerForestCapacityStartupReadFree_symbol (value : SteinerForestArcHeaderSymbol) :
    steinerForestCapacityStartupReadFree (steinerForestCapacityStartupFreeSymbol value) = some value := by
  cases value with
  | inl tag => cases tag; rfl
  | inr value => rfl

private def capacityStartupBoot {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List CapacityStartupSymbol :=
  (encodeSteinerUnaryWeightedBoot prices).map steinerForestCapacityStartupBootSymbol
private def capacityStartupPaid {n : ℕ} (paid : List (Fin n × Fin n)) : List CapacityStartupSymbol :=
  (encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)).map capacityStartupField
private def capacityStartupCount (count : ℕ) : List CapacityStartupSymbol :=
  (encodeSteinerUnaryArcEnumerationInput count).map capacityStartupField
private def capacityStartupMask (mask : List Bool) : List CapacityStartupSymbol := mask.map (capacityStartupField ∘ some)

/-- Retain the exact boot input and the exact counted mask input for rounding. -/
def steinerUnaryForestCapacityStartupFieldsAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (mask : List Bool) : List CapacityStartupSymbol :=
  capacityStartupBoot prices ++ capacityStartupMark ::
    (encodeSteinerUnaryForestIntrinsicFreeInput n mask).map steinerForestCapacityStartupFreeSymbol

private theorem capacityStartupInputShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (mask : List Bool) :
    steinerUnaryForestWeightedStartupAnswer prices paid mask =
      capacityStartupBoot prices ++ capacityStartupMark :: (capacityStartupPaid paid ++ capacityStartupMark ::
        (capacityStartupCount n ++ capacityStartupMark :: steinerForestWeightedStartupBoundary :: capacityStartupMask mask)) := by
  let B : SteinerWeightedSharedTraceSymbol := Sum.inl ()
  let P := (encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)).map steinerWeightedSharedTraceFieldSymbol
  let C := (encodeSteinerUnaryArcEnumerationInput n).map steinerWeightedSharedTraceFieldSymbol
  have suffix : encodeSteinerUnaryWeightedSharedTraceSuffix paid [] = B::(P++B::(C++[B])) := by
    change B::((P++[B])++(C++[B])++[]) = _
    simp only [List.append_nil,List.append_assoc,List.singleton_append]
  rw [steinerUnaryForestWeightedStartupAnswer,suffix]
  simp only [List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append,
    capacityStartupBoot,capacityStartupMark,capacityStartupPaid,capacityStartupCount,capacityStartupMask,P,C,B]
  rfl

private theorem capacityStartupOutputShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (mask : List Bool) :
    steinerUnaryForestCapacityStartupFieldsAnswer prices mask =
      capacityStartupBoot prices ++ capacityStartupMark ::
        (capacityStartupCount n ++ capacityStartupMark :: capacityStartupMask mask) := by
  change capacityStartupBoot prices ++ capacityStartupMark ::
    (((encodeSteinerUnaryArcEnumerationInput n).map (Sum.inr : Option Bool → SteinerForestArcHeaderSymbol) ++
      Sum.inl () :: mask.map (fun bit => Sum.inr (some bit))).map steinerForestCapacityStartupFreeSymbol) = _
  simp only [List.map_append,List.map_cons,List.map_map]
  rfl

private inductive CapacityStartupKeep where
  | boot | count | mask
  deriving DecidableEq
private instance : Fintype CapacityStartupKeep where
  elems := {.boot,.count,.mask}
  complete := by intro part; cases part <;> simp

private inductive CapacityStartupFieldsLabel where
  | keep (part : CapacityStartupKeep) | dropPaid | consumeMaskBoundary | restore
  deriving Fintype

private abbrev CapacityStartupFieldsRegister := Option CapacityStartupSymbol
private abbrev CapacityStartupFieldsCode := StackMachineTag.Program (Fin 3) CapacityStartupSymbol CapacityStartupFieldsLabel
  CapacityStartupFieldsRegister

private def capacityStartupKeepBoundary : CapacityStartupKeep → Option CapacityStartupSymbol
  | .boot | .count => some capacityStartupMark
  | .mask => none
private def capacityStartupKeepInsert : CapacityStartupKeep → List CapacityStartupSymbol
  | .boot | .count => [capacityStartupMark]
  | .mask => []
private def capacityStartupKeepNext : CapacityStartupKeep → CapacityStartupFieldsLabel
  | .boot => .dropPaid
  | .count => .consumeMaskBoundary
  | .mask => .restore

private def capacityStartupMove (part : CapacityStartupKeep) :
    StackPrefixMove (Fin 3) CapacityStartupSymbol CapacityStartupFieldsLabel CapacityStartupFieldsRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := capacityStartupKeepBoundary part
  insert := capacityStartupKeepInsert part
  again := .keep part
  after := some (capacityStartupKeepNext part)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def capacityStartupRestore : StackPrefixMove (Fin 3) CapacityStartupSymbol CapacityStartupFieldsLabel CapacityStartupFieldsRegister where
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

private def capacityStartupGoto (label : CapacityStartupFieldsLabel) : CapacityStartupFieldsCode :=
  load (fun _ => none) (goto fun _ => label)

private def capacityStartupProgram : CapacityStartupFieldsLabel → CapacityStartupFieldsCode
  | .keep part => (capacityStartupMove part).code
  | .dropPaid => pop 0 (fun _ seen => seen) <|
    branch Option.isSome
      (branch (fun seen => decide (seen = some capacityStartupMark)) (capacityStartupGoto (.keep .count)) (capacityStartupGoto .dropPaid))
      (load (fun _ => none) halt)
  | .consumeMaskBoundary => pop 0 (fun _ seen => seen) <|
    branch (fun seen => decide (seen = some steinerForestWeightedStartupBoundary)) (capacityStartupGoto (.keep .mask))
      (load (fun _ => none) halt)
  | .restore => capacityStartupRestore.code

/-- Extract both capacity startup operands in a single scan and restore their original order. -/
abbrev steinerUnaryForestCapacityStartupFieldsMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := CapacityStartupSymbol
  Λ := CapacityStartupFieldsLabel
  σ := CapacityStartupFieldsRegister
  m := capacityStartupProgram
  main := .keep .boot
  initialState := none

private def capacityStartupTapes (input archive output : List CapacityStartupSymbol) : Fin 3 → List CapacityStartupSymbol :=
  fun slot => if slot = 0 then input else if slot = 1 then archive else output

private theorem capacityStartupUpdateInput (input archive output word : List CapacityStartupSymbol) :
    Function.update (capacityStartupTapes input archive output) 0 word = capacityStartupTapes word archive output := by
  funext slot
  fin_cases slot <;> simp [capacityStartupTapes,Function.update]

private theorem capacityStartupUpdateArchive (input archive output word : List CapacityStartupSymbol) :
    Function.update (capacityStartupTapes input archive output) 1 word = capacityStartupTapes input word output := by
  funext slot
  fin_cases slot <;> simp [capacityStartupTapes,Function.update]

private theorem capacityStartupUpdateOutput (input archive output word : List CapacityStartupSymbol) :
    Function.update (capacityStartupTapes input archive output) 2 word = capacityStartupTapes input archive word := by
  funext slot
  fin_cases slot <;> simp [capacityStartupTapes,Function.update]

private def capacityStartupCfg (label : Option CapacityStartupFieldsLabel) (input archive output : List CapacityStartupSymbol) :
    steinerUnaryForestCapacityStartupFieldsMachine.Cfg := ⟨label,none,capacityStartupTapes input archive output⟩
private abbrev CapacityStartupRun (a b : steinerUnaryForestCapacityStartupFieldsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestCapacityStartupFieldsMachine.step a (some b) clock

private def capacityStartupOne {a b : steinerUnaryForestCapacityStartupFieldsMachine.Cfg}
    (transition : steinerUnaryForestCapacityStartupFieldsMachine.step a = some b) : CapacityStartupRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def capacityStartupThen {a b c : steinerUnaryForestCapacityStartupFieldsMachine.Cfg} {x y : ℕ}
    (first : CapacityStartupRun a b x) (last : CapacityStartupRun b c y) : CapacityStartupRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def capacityStartupKeepRun (part : CapacityStartupKeep) (word boundary old : List CapacityStartupSymbol)
    (allowed : ∀ value ∈ word, (capacityStartupMove part).accept (some value) = true)
    (stop : (capacityStartupMove part).accept boundary.head? = false) :
    CapacityStartupRun (capacityStartupCfg (some (.keep part)) (word++boundary) old [])
      (capacityStartupCfg (some (capacityStartupKeepNext part)) boundary.tail (capacityStartupKeepInsert part++word.reverse++old) [])
      (word.length+1) := by
  let source := capacityStartupTapes (word++boundary) old []
  have previous : source 1 = old := rfl
  have move := (capacityStartupMove part).run (host := capacityStartupProgram) rfl word boundary source rfl allowed stop
  have updated : (capacityStartupMove part).afterTapes word boundary source =
      capacityStartupTapes boundary.tail (capacityStartupKeepInsert part++word.reverse++old) [] := by
    change Function.update (Function.update source (1 : Fin 3) (capacityStartupKeepInsert part++word.reverse++source 1)) 0
      boundary.tail = _
    rw [previous]
    unfold source
    rw [capacityStartupUpdateArchive,capacityStartupUpdateInput]
  rw [updated] at move
  exact move

private def capacityStartupDrop (word tail archive : List CapacityStartupSymbol) (safe : capacityStartupMark ∉ word) :
    CapacityStartupRun (capacityStartupCfg (some .dropPaid) (word++capacityStartupMark::tail) archive [])
      (capacityStartupCfg (some (.keep .count)) tail archive []) (word.length+1) := by
  induction word with
  | nil =>
    apply capacityStartupOne
    change some (TM2.stepAux (capacityStartupProgram .dropPaid) none (capacityStartupTapes (capacityStartupMark::tail) archive [])) = _
    have input : capacityStartupTapes (capacityStartupMark::tail) archive [] 0 = capacityStartupMark::tail := rfl
    simp only [capacityStartupProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
      decide_true,capacityStartupGoto,capacityStartupUpdateInput]
    rfl
  | cons symbol word ih =>
    have valid : symbol ≠ capacityStartupMark := fun same => safe (same ▸ List.mem_cons_self)
    have one : CapacityStartupRun (capacityStartupCfg (some .dropPaid) ((symbol::word)++capacityStartupMark::tail) archive [])
        (capacityStartupCfg (some .dropPaid) (word++capacityStartupMark::tail) archive []) 1 := by
      apply capacityStartupOne
      change some (TM2.stepAux (capacityStartupProgram .dropPaid) none
        (capacityStartupTapes (symbol::(word++capacityStartupMark::tail)) archive [])) = _
      have input : capacityStartupTapes (symbol::(word++capacityStartupMark::tail)) archive [] 0 =
          symbol::(word++capacityStartupMark::tail) := rfl
      simp only [capacityStartupProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
        Option.some.injEq,valid,decide_false,Bool.cond_false,capacityStartupGoto,capacityStartupUpdateInput]
      rfl
    simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using capacityStartupThen one (ih (fun found => safe (List.mem_cons_of_mem _ found)))

private def capacityStartupConsumeMask (tail archive : List CapacityStartupSymbol) :
    CapacityStartupRun (capacityStartupCfg (some .consumeMaskBoundary) (steinerForestWeightedStartupBoundary::tail) archive [])
      (capacityStartupCfg (some (.keep .mask)) tail archive []) 1 := by
  apply capacityStartupOne
  change some (TM2.stepAux (capacityStartupProgram .consumeMaskBoundary) none
    (capacityStartupTapes (steinerForestWeightedStartupBoundary::tail) archive [])) = _
  have input : capacityStartupTapes (steinerForestWeightedStartupBoundary::tail) archive [] 0 = steinerForestWeightedStartupBoundary::tail := rfl
  simp only [capacityStartupProgram,TM2.stepAux,input,List.head?_cons,List.tail_cons,decide_true,Bool.cond_true,
    capacityStartupGoto,capacityStartupUpdateInput]
  rfl

private def capacityStartupFinish (word : List CapacityStartupSymbol) :
    CapacityStartupRun (capacityStartupCfg (some .restore) [] word.reverse []) (capacityStartupCfg none [] [] word) (word.length+1) := by
  have move := capacityStartupRestore.runAll (host := capacityStartupProgram) rfl word.reverse (capacityStartupTapes [] word.reverse []) rfl rfl
  have empty : capacityStartupTapes [] word.reverse [] 2 = [] := rfl
  change EvalsToInTime (TM2.step capacityStartupProgram) ⟨some .restore,none,capacityStartupTapes [] word.reverse []⟩
    (some ⟨none,none,capacityStartupTapes [] [] word⟩) (word.length+1)
  simpa only [StackPrefixMove.afterTapes,capacityStartupRestore,capacityStartupUpdateOutput,capacityStartupUpdateArchive,List.tail_nil,
    empty,List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse] using move

/-- Only the paid-key word and its extra boundaries are discarded. The clock is linear in the native startup word. -/
def steinerUnaryForestCapacityStartupFieldsMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (mask : List Bool) :
    let raw := steinerUnaryForestWeightedStartupAnswer prices paid mask
    TM2OutputsInTime steinerUnaryForestCapacityStartupFieldsMachine raw
      (some (steinerUnaryForestCapacityStartupFieldsAnswer prices mask)) (2*raw.length+2) := by
  let raw := steinerUnaryForestWeightedStartupAnswer prices paid mask
  let out := steinerUnaryForestCapacityStartupFieldsAnswer prices mask
  let B := capacityStartupBoot prices
  let P := capacityStartupPaid paid
  let C := capacityStartupCount n
  let F := capacityStartupMask mask
  let rest := C++capacityStartupMark::steinerForestWeightedStartupBoundary::F
  let afterBoot := capacityStartupMark::B.reverse
  let afterCount := capacityStartupMark::(C.reverse++afterBoot)
  have bootAllowed (value : CapacityStartupSymbol) (member : value ∈ B) :
      (capacityStartupMove .boot).accept (some value) = true := by
    obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp member
    rfl
  have clean : capacityStartupMark ∉ P := by
    intro present
    obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
    simp only [capacityStartupField,capacityStartupMark,steinerForestWeightedStartupSymbol,steinerWeightedSharedTraceFieldSymbol,
      steinerWeightedSharedTraceBootSymbol,Sum.inl.injEq,reduceCtorEq] at same
  have countAllowed (value : CapacityStartupSymbol) (member : value ∈ C) :
      (capacityStartupMove .count).accept (some value) = true := by
    obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp member
    rfl
  have maskAllowed (value : CapacityStartupSymbol) : (capacityStartupMove .mask).accept (some value) = true := by
    simp [StackPrefixMove.accept,capacityStartupMove,capacityStartupKeepBoundary]
  have boot := capacityStartupKeepRun .boot B (capacityStartupMark::(P++capacityStartupMark::rest)) [] bootAllowed rfl
  have drop := capacityStartupDrop P rest afterBoot clean
  have count := capacityStartupKeepRun .count C (capacityStartupMark::steinerForestWeightedStartupBoundary::F) afterBoot countAllowed rfl
  have consume := capacityStartupConsumeMask F afterCount
  have flags := capacityStartupKeepRun .mask F [] afterCount (fun value _ => maskAllowed value) rfl
  have outputShape : out = B++capacityStartupMark::(C++capacityStartupMark::F) := capacityStartupOutputShape prices mask
  have reversed : F.reverse++afterCount = out.reverse := by
    rw [outputShape]
    simp only [afterCount,afterBoot,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  simp only [capacityStartupKeepInsert,List.singleton_append,List.append_nil,List.tail_cons,capacityStartupKeepNext] at boot
  simp only [capacityStartupKeepInsert,List.singleton_append,List.tail_cons,capacityStartupKeepNext] at count
  simp only [List.append_nil,capacityStartupKeepInsert,List.nil_append,List.tail_nil,capacityStartupKeepNext] at flags
  rw [reversed] at flags
  have finish := capacityStartupFinish out
  have run := capacityStartupThen (capacityStartupThen (capacityStartupThen (capacityStartupThen (capacityStartupThen boot drop) count) consume) flags) finish
  have start : initList steinerUnaryForestCapacityStartupFieldsMachine raw =
      capacityStartupCfg (some (.keep .boot)) (B++capacityStartupMark::(P++capacityStartupMark::rest)) [] [] := by
    rw [show raw = _ from capacityStartupInputShape prices paid mask]
    apply congrArg (TM2.Cfg.mk (some (CapacityStartupFieldsLabel.keep .boot)) none)
    funext slot
    fin_cases slot <;> rfl
  have last : haltList steinerUnaryForestCapacityStartupFieldsMachine out = capacityStartupCfg none [] [] out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestCapacityStartupFieldsMachine raw) (some (haltList _ out)) _
  rw [start,last]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have inputShape : raw = B++capacityStartupMark::(P++capacityStartupMark::rest) := capacityStartupInputShape prices paid mask
  change _ ≤ 2*raw.length+2
  rw [inputShape,outputShape]
  simp only [rest,List.length_append,List.length_cons]
  omega

/-- The operands come from the live original-graph startup result. -/
noncomputable def steinerUnaryForestCapacityStartupFieldsMachine_fromOriginal {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput graph.toFinset h []
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights graph.toFinset h)
    let raw := steinerUnaryForestOriginalStartupAnswer h graph
    TM2OutputsInTime steinerUnaryForestCapacityStartupFieldsMachine raw
      (some (steinerUnaryForestCapacityStartupFieldsAnswer prepared.prices mask)) (2*raw.length+2) := by
  exact steinerUnaryForestCapacityStartupFieldsMachine_run _ _ _

/-- The filter and the order-restoring pass have a uniform linear transition bound. -/
noncomputable def steinerUnaryForestCapacityStartupFieldsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) × List (Fin n × Fin n) × List Bool =>
        steinerUnaryForestWeightedStartupAnswer input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestCapacityStartupFieldsAnswer input.2.1 input.2.2.2) where
  tm := steinerUnaryForestCapacityStartupFieldsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryForestCapacityStartupFieldsMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- Discarding the paid-key field and extra markers can only shorten the startup word. -/
theorem steinerUnaryForestCapacityStartupFieldsAnswer_length_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (mask : List Bool) :
    (steinerUnaryForestCapacityStartupFieldsAnswer prices mask).length ≤ (steinerUnaryForestWeightedStartupAnswer prices paid mask).length := by
  rw [capacityStartupOutputShape,capacityStartupInputShape]
  simp only [List.length_append,List.length_cons]
  omega

end OnlineReachabilityPreservers
