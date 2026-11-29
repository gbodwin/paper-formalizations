import OnlineReachabilityPreservers.SteinerForestRankFields
import OnlineReachabilityPreservers.SteinerUnaryDivModMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Three native divisions recover the numeric fields of a metric-forest vertex rank. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The four numeric digits of a forest rank, before decoding the bounded history. -/
structure SteinerForestRankIndices where
  layer : ℕ
  root : ℕ
  side : ℕ
  history : ℕ
  deriving DecidableEq, Repr

/-- Split the history block, direction bit, and root and layer fields. -/
def steinerForestRankIndices (vertices historyBlock rank : ℕ) : SteinerForestRankIndices :=
  let upper := rank / historyBlock
  let rootLayer := upper / 2
  ⟨rootLayer / vertices, rootLayer % vertices, upper % 2, rank % historyBlock⟩

/-- The numeric digits give the arithmetic forest fields once the history is unranked. -/
theorem steinerForestRankFields_fromIndices (n h rank : ℕ) :
    let digits := steinerForestRankIndices n (heightLexBlockCount n h) rank
    steinerForestRankFields n h rank =
      ⟨digits.layer, digits.root, digits.side == 1, steinerUnrankHeightHistory n h digits.history⟩ := rfl

private abbrev IndicesSymbol := Option Bool
private def indicesTally : IndicesSymbol := some true
private def indicesCapEnd : IndicesSymbol := some false
private def indicesUnary (value : ℕ) : List IndicesSymbol := List.replicate value indicesTally

/-- Input lists the number of vertices, then the history block size and rank. -/
def encodeSteinerUnaryForestRankIndices (input : ℕ × ℕ × ℕ) : List (Option Bool) :=
  indicesUnary input.1 ++ indicesCapEnd :: encodeSteinerUnaryDivMod (input.2.2, input.2.1)

/-- Output lists the layer, root, direction number, and history rank in four unary fields. -/
def encodeSteinerUnaryForestRankDigits (digits : SteinerForestRankIndices) : List (Option Bool) :=
  indicesUnary digits.layer ++ none ::
    (indicesUnary digits.root ++ none :: (indicesUnary digits.side ++ none :: indicesUnary digits.history))

/-- The numeric forest digits computed from the supplied graph size, block size, and rank. -/
def steinerUnaryForestRankIndicesAnswer (input : ℕ × ℕ × ℕ) : List (Option Bool) :=
  encodeSteinerUnaryForestRankDigits (steinerForestRankIndices input.1 input.2.1 input.2.2)

private abbrev IndicesDivMod := steinerUnaryDivModMachine
private instance : Fintype IndicesDivMod.Λ := IndicesDivMod.ΛFin
private instance : Fintype IndicesDivMod.σ := IndicesDivMod.σFin

private inductive IndicesStage where
  | rank | side | root
  deriving DecidableEq

private instance : Fintype IndicesStage where
  elems := {.rank,.side,.root}
  complete stage := by cases stage <;> decide

private inductive IndicesCopy where
  | vertices | reverseRank | beginRank | upper | saveHistory | rootLayer
  | saveSide | restoreSize | reverseAnswer | outputHistory | outputSide | outputPrefix
  deriving DecidableEq

private instance : Fintype IndicesCopy where
  elems := {.vertices,.reverseRank,.beginRank,.upper,.saveHistory,.rootLayer,.saveSide,
    .restoreSize,.reverseAnswer,.outputHistory,.outputSide,.outputPrefix}
  complete part := by cases part <;> decide

private inductive IndicesLabel where
  | copy (part : IndicesCopy)
  | divide (stage : IndicesStage) (label : IndicesDivMod.Λ)
  deriving Fintype

private abbrev IndicesTapes := Fin 17 → List IndicesSymbol
private abbrev IndicesRegister := Option IndicesSymbol × IndicesDivMod.σ
private abbrev IndicesCode := StackMachineTag.Program (Fin 17) IndicesSymbol IndicesLabel IndicesRegister

private def indicesInitial : IndicesRegister := (none, IndicesDivMod.initialState)
private def indicesGoto (label : IndicesLabel) : IndicesCode :=
  load (fun _ => indicesInitial) (goto fun _ => label)
private def indicesHalt : IndicesCode := load (fun _ => indicesInitial) halt

private def indicesSlots : Fin 11 ↪ Fin 17 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def indicesTag (stage : IndicesStage) :
    StackMachineTag IndicesSymbol IndicesSymbol IndicesDivMod.Λ IndicesLabel IndicesDivMod.σ IndicesRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .divide stage
  writeRegister r := (none,r)
  readRegister r := r.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def indicesReturn : IndicesStage → IndicesLabel
  | .rank => .copy .upper
  | .side => .copy .rootLayer
  | .root => .copy .reverseAnswer

private def indicesSource : IndicesCopy → Fin 17
  | .vertices | .reverseRank => 11
  | .beginRank | .outputPrefix => 15
  | .upper | .saveHistory | .rootLayer | .saveSide | .reverseAnswer => 10
  | .restoreSize => 12
  | .outputHistory => 13
  | .outputSide => 14

private def indicesDestination : IndicesCopy → Fin 17
  | .vertices => 12
  | .reverseRank | .reverseAnswer => 15
  | .beginRank | .upper | .rootLayer | .restoreSize => 6
  | .saveHistory => 13
  | .saveSide => 14
  | .outputHistory | .outputSide | .outputPrefix => 16

private def indicesStop : IndicesCopy → Option IndicesSymbol
  | .vertices => some indicesCapEnd
  | .upper | .rootLayer => some none
  | _ => none

private def indicesCopyMark : IndicesCopy → List IndicesSymbol
  | .upper => [indicesTally,indicesTally,none]
  | .rootLayer | .outputHistory | .outputSide => [none]
  | _ => []

private def indicesNext : IndicesCopy → Option IndicesLabel
  | .vertices => some (.copy .reverseRank)
  | .reverseRank => some (.copy .beginRank)
  | .beginRank => some (.divide .rank IndicesDivMod.main)
  | .upper => some (.copy .saveHistory)
  | .saveHistory => some (.divide .side IndicesDivMod.main)
  | .rootLayer => some (.copy .saveSide)
  | .saveSide => some (.copy .restoreSize)
  | .restoreSize => some (.divide .root IndicesDivMod.main)
  | .reverseAnswer => some (.copy .outputHistory)
  | .outputHistory => some (.copy .outputSide)
  | .outputSide => some (.copy .outputPrefix)
  | .outputPrefix => none

private def indicesPushPrefix (slot : Fin 17) : List IndicesSymbol → IndicesCode → IndicesCode
  | [], continuation => continuation
  | value :: rest, continuation => indicesPushPrefix slot rest (push slot (fun _ => value) continuation)

private def indicesAccept (part : IndicesCopy) (seen : Option IndicesSymbol) : Bool :=
  match seen with
  | none => false
  | some value => some value != indicesStop part

private def indicesProgram : IndicesLabel → IndicesCode
  | .divide stage label => StackIndexEmbedding.statement indicesSlots
      ((indicesTag stage).returningStatement (indicesReturn stage) (IndicesDivMod.m label))
  | .copy part =>
    pop (indicesSource part) (fun _ seen => (seen,IndicesDivMod.initialState)) <|
      branch (fun register => indicesAccept part register.1)
        (push (indicesDestination part) (fun register => register.1.getD none) (indicesGoto (.copy part)))
        (indicesPushPrefix (indicesDestination part) (indicesCopyMark part)
          ((indicesNext part).elim indicesHalt indicesGoto))

/-- Read a unary forest rank and use three native divisions to produce its four numeric digits. -/
abbrev steinerUnaryForestRankIndicesMachine : FinTM2 where
  K := Fin 17
  k₀ := 11
  k₁ := 16
  Γ _ := IndicesSymbol
  Λ := IndicesLabel
  σ := IndicesRegister
  m := indicesProgram
  main := .copy .vertices
  initialState := indicesInitial

private def indicesCfg (state : Option IndicesLabel) (tapes : IndicesTapes) : steinerUnaryForestRankIndicesMachine.Cfg :=
  ⟨state,indicesInitial,tapes⟩

private def indicesEmpty : IndicesTapes := fun _ => []

private abbrev IndicesRun (a b : steinerUnaryForestRankIndicesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRankIndicesMachine.step a (some b) clock

private def indicesOne {a b : steinerUnaryForestRankIndicesMachine.Cfg}
    (step : steinerUnaryForestRankIndicesMachine.step a = some b) : IndicesRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def indicesThen {a b c : steinerUnaryForestRankIndicesMachine.Cfg} {x y : ℕ}
    (first : IndicesRun a b x) (next : IndicesRun b c y) : IndicesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def indicesWithin {a b : steinerUnaryForestRankIndicesMachine.Cfg} {x y : ℕ}
    (run : IndicesRun a b x) (fits : x ≤ y) : IndicesRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem indicesApart (part : IndicesCopy) : indicesSource part ≠ indicesDestination part := by
  cases part <;> decide

private theorem indicesPushPrefix_run (slot : Fin 17) (word : List IndicesSymbol) (rest : IndicesCode)
    (register : IndicesRegister) (tapes : IndicesTapes) :
    TM2.stepAux (indicesPushPrefix slot word rest) register tapes =
      TM2.stepAux rest register (Function.update tapes slot (word ++ tapes slot)) := by
  induction word generalizing rest with
  | nil =>
    simp only [indicesPushPrefix,List.nil_append,Function.update_eq_self]
  | cons value word ih =>
    rw [indicesPushPrefix,ih]
    simp only [TM2.stepAux,Function.update_self,Function.update_idem,List.cons_append]

private theorem indicesCopyOne (part : IndicesCopy) (value : IndicesSymbol)
    (allowed : indicesAccept part (some value) = true)
    (rest old : List IndicesSymbol) (tapes : IndicesTapes) :
    steinerUnaryForestRankIndicesMachine.step
      (indicesCfg (some (.copy part)) (Function.update (Function.update tapes (indicesDestination part) old)
        (indicesSource part) (value :: rest))) =
      some (indicesCfg (some (.copy part)) (Function.update
        (Function.update tapes (indicesDestination part) (value :: old)) (indicesSource part) rest)) := by
  change some (TM2.stepAux (indicesProgram (.copy part)) indicesInitial
    (Function.update (Function.update tapes (indicesDestination part) old) (indicesSource part) (value :: rest))) = _
  simp only [indicesProgram,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
    allowed,Bool.cond_true,Option.getD_some,Function.update_of_ne (indicesApart part).symm,
    Function.update_comm (indicesApart part),indicesGoto]
  rfl

private theorem indicesCopyStop (part : IndicesCopy) (boundary old : List IndicesSymbol)
    (stop : indicesAccept part boundary.head? = false) (tapes : IndicesTapes) :
    steinerUnaryForestRankIndicesMachine.step
      (indicesCfg (some (.copy part)) (Function.update (Function.update tapes (indicesDestination part) old)
        (indicesSource part) boundary)) =
      some (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ old))
          (indicesSource part) boundary.tail)) := by
  change some (TM2.stepAux (indicesProgram (.copy part)) indicesInitial
    (Function.update (Function.update tapes (indicesDestination part) old) (indicesSource part) boundary)) = _
  simp only [indicesProgram,TM2.stepAux,Function.update_self,Function.update_idem,stop,Bool.cond_false,
    indicesPushPrefix_run,Function.update_of_ne (indicesApart part).symm,Function.update_comm (indicesApart part)]
  cases indicesNext part <;> rfl

private def indicesCopyRun (part : IndicesCopy) (word boundary old : List IndicesSymbol) (tapes : IndicesTapes)
    (allowed : ∀ value ∈ word, indicesAccept part (some value) = true)
    (stop : indicesAccept part boundary.head? = false) :
    IndicesRun (indicesCfg (some (.copy part)) (Function.update (Function.update tapes (indicesDestination part) old)
        (indicesSource part) (word ++ boundary)))
      (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ word.reverse ++ old))
          (indicesSource part) boundary.tail)) (word.length + 1) := by
  induction word generalizing old with
  | nil =>
    simpa only [List.nil_append,List.reverse_nil,List.append_nil,List.length_nil,Nat.zero_add] using
      indicesOne (indicesCopyStop part boundary old stop tapes)
  | cons value rest ih =>
    have one := indicesOne (indicesCopyOne part value (allowed value List.mem_cons_self) (rest ++ boundary) old tapes)
    have more := ih (value :: old) (fun symbol present => allowed symbol (List.mem_cons_of_mem value present))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm]
      using indicesThen one more

private def indicesCopyFrom (part : IndicesCopy) (word boundary : List IndicesSymbol) (tapes : IndicesTapes)
    (shape : tapes (indicesSource part) = word ++ boundary)
    (allowed : ∀ value ∈ word, indicesAccept part (some value) = true)
    (stop : indicesAccept part boundary.head? = false) :
    IndicesRun (indicesCfg (some (.copy part)) tapes)
      (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ word.reverse ++ tapes (indicesDestination part)))
          (indicesSource part) boundary.tail)) (word.length + 1) := by
  have move := indicesCopyRun part word boundary (tapes (indicesDestination part)) tapes allowed stop
  rw [Function.update_eq_self,← shape,Function.update_eq_self] at move
  exact move

private def indicesCopyAll (part : IndicesCopy) (word : List IndicesSymbol) (tapes : IndicesTapes)
    (shape : tapes (indicesSource part) = word) (accept : indicesStop part = none) :
    IndicesRun (indicesCfg (some (.copy part)) tapes)
      (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ word.reverse ++ tapes (indicesDestination part)))
          (indicesSource part) [])) (word.length + 1) := by
  have allowed (value : IndicesSymbol) : indicesAccept part (some value) = true := by simp [indicesAccept,accept]
  exact indicesCopyFrom part word [] tapes (by simpa only [List.append_nil] using shape) (fun value _ => allowed value) rfl

private def indicesCopyUnary (part : IndicesCopy) (value : ℕ) (boundary : List IndicesSymbol) (tapes : IndicesTapes)
    (shape : tapes (indicesSource part) = indicesUnary value ++ boundary)
    (allowed : indicesAccept part (some indicesTally) = true)
    (stop : indicesAccept part boundary.head? = false) :
    IndicesRun (indicesCfg (some (.copy part)) tapes)
      (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ indicesUnary value ++ tapes (indicesDestination part)))
          (indicesSource part) boundary.tail)) (value + 1) := by
  have tally (symbol : IndicesSymbol) (occurs : symbol ∈ indicesUnary value) : indicesAccept part (some symbol) = true := by
    obtain rfl := List.eq_of_mem_replicate occurs
    exact allowed
  simpa only [indicesUnary,List.reverse_replicate,List.length_replicate] using
    indicesCopyFrom part (indicesUnary value) boundary tapes shape tally stop

private noncomputable def indicesDivide (stage : IndicesStage) (n d : ℕ) (passive : IndicesTapes)
    (quiet : ∀ i : Fin 11, passive (indicesSlots i) = []) :
    let input := encodeSteinerUnaryDivMod (n,d)
    IndicesRun (indicesCfg (some (.divide stage IndicesDivMod.main)) (Function.update passive 6 input))
      (indicesCfg (some (indicesReturn stage)) (Function.update passive 10 (steinerUnaryDivModAnswer (n,d))))
        (16*input.length+12) := by
  let input := encodeSteinerUnaryDivMod (n,d)
  let output := steinerUnaryDivModAnswer (n,d)
  let tag := indicesTag stage
  have mountedStart := StackIndexEmbedding.mountedReturn_singleton indicesSlots tag (indicesReturn stage) passive quiet rfl
    (initList IndicesDivMod input) 6 input (.divide stage IndicesDivMod.main) indicesInitial rfl rfl (fun _ => rfl)
  have mountedEnd := StackIndexEmbedding.mountedReturn_singleton indicesSlots tag (indicesReturn stage) passive quiet rfl
    (haltList IndicesDivMod output) 10 output (indicesReturn stage) indicesInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run indicesSlots tag (indicesReturn stage) passive
    (base := IndicesDivMod.m) (host := indicesProgram) (fun _ => rfl) (steinerUnaryDivModMachine_run (n,d))
  rw [mountedStart,mountedEnd] at run
  exact run

private theorem indicesDivisionInput (n d : ℕ) :
    encodeSteinerUnaryDivMod (n,d) = indicesUnary d ++ none :: indicesUnary n := rfl

private theorem indicesDivisionOutput (n d : ℕ) :
    steinerUnaryDivModAnswer (n,d) = indicesUnary (n/d) ++ none :: indicesUnary (n%d) := rfl

private theorem indicesDivisionLength (n d : ℕ) : (encodeSteinerUnaryDivMod (n,d)).length = d+n+1 := by
  rw [indicesDivisionInput]
  simp only [indicesUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private def indicesArrange {first : steinerUnaryForestRankIndicesMachine.Cfg} {label : Option IndicesLabel}
    {tapes assembled : IndicesTapes} {clock : ℕ}
    (run : IndicesRun first (indicesCfg label tapes) clock) (same : tapes = assembled) :
    IndicesRun first (indicesCfg label assembled) clock := same ▸ run

private def indicesDrainUnary (part : IndicesCopy) (value : ℕ) (tapes : IndicesTapes)
    (shape : tapes (indicesSource part) = indicesUnary value) (accept : indicesStop part = none) :
    IndicesRun (indicesCfg (some (.copy part)) tapes)
      (indicesCfg (indicesNext part) (Function.update
        (Function.update tapes (indicesDestination part) (indicesCopyMark part ++ indicesUnary value ++ tapes (indicesDestination part)))
          (indicesSource part) [])) (value + 1) := by
  simpa only [indicesUnary,List.reverse_replicate,List.length_replicate] using
    indicesCopyAll part (indicesUnary value) tapes shape accept

private def indicesHeldSize (n : ℕ) : IndicesTapes :=
  Function.update indicesEmpty 12 (indicesUnary n)

private def indicesHeldHistory (n history : ℕ) : IndicesTapes :=
  Function.update (indicesHeldSize n) 13 (indicesUnary history)

private def indicesHeldTail (history side : ℕ) : IndicesTapes :=
  Function.update (Function.update indicesEmpty 13 (indicesUnary history)) 14 (indicesUnary side)

private def indicesPrepare (n base rank : ℕ) :
    let input := encodeSteinerUnaryDivMod (rank,base)
    IndicesRun (indicesCfg (some (.copy .vertices)) (Function.update indicesEmpty 11
        (encodeSteinerUnaryForestRankIndices (n,base,rank))))
      (indicesCfg (some (.divide .rank IndicesDivMod.main)) (Function.update (indicesHeldSize n) 6 input))
      (n + 2*input.length + 3) := by
  let input := encodeSteinerUnaryDivMod (rank,base)
  let raw := Function.update indicesEmpty 11 (encodeSteinerUnaryForestRankIndices (n,base,rank))
  let block := Function.update (indicesHeldSize n) 11 input
  let reversed := Function.update (indicesHeldSize n) 15 input.reverse
  have save : IndicesRun (indicesCfg (some (.copy .vertices)) raw) (indicesCfg (some (.copy .reverseRank)) block)
      (n+1) := by
    refine indicesArrange (indicesCopyUnary .vertices n (indicesCapEnd::input) raw rfl rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have flip : IndicesRun (indicesCfg (some (.copy .reverseRank)) block) (indicesCfg (some (.copy .beginRank)) reversed)
      (input.length+1) := by
    refine indicesArrange (indicesCopyAll .reverseRank input block rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have feed : IndicesRun (indicesCfg (some (.copy .beginRank)) reversed)
      (indicesCfg (some (.divide .rank IndicesDivMod.main)) (Function.update (indicesHeldSize n) 6 input))
      (input.reverse.length+1) := by
    refine indicesArrange (indicesCopyAll .beginRank input.reverse reversed rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _)
  rw [List.length_reverse] at feed
  change IndicesRun _ _ (n+2*input.length+3)
  exact indicesWithin (indicesThen (indicesThen save flip) feed) (by omega)

private def indicesFeedSide (n upper history : ℕ) :
    IndicesRun (indicesCfg (some (.copy .upper)) (Function.update (indicesHeldSize n) 10
        (indicesUnary upper ++ none :: indicesUnary history)))
      (indicesCfg (some (.divide .side IndicesDivMod.main)) (Function.update (indicesHeldHistory n history) 6
        (encodeSteinerUnaryDivMod (upper,2))))
      (upper + history + 2) := by
  let passive := indicesHeldSize n
  let output := Function.update passive 10 (indicesUnary upper ++ none :: indicesUnary history)
  let fed := Function.update passive 6 (encodeSteinerUnaryDivMod (upper,2))
  let separated := Function.update fed 10 (indicesUnary history)
  have frame : IndicesRun (indicesCfg (some (.copy .upper)) output)
      (indicesCfg (some (.copy .saveHistory)) separated) (upper+1) := by
    refine indicesArrange (indicesCopyUnary .upper upper (none::indicesUnary history) output rfl rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (fun word => [indicesTally,indicesTally,none] ++ word) (List.append_nil _)
  have save : IndicesRun (indicesCfg (some (.copy .saveHistory)) separated)
      (indicesCfg (some (.divide .side IndicesDivMod.main)) (Function.update (indicesHeldHistory n history) 6
        (encodeSteinerUnaryDivMod (upper,2)))) (history+1) := by
    refine indicesArrange (indicesDrainUnary .saveHistory history separated rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  exact indicesWithin (indicesThen frame save) (by omega)

private def indicesFeedRoot (n history rootLayer side : ℕ) :
    IndicesRun (indicesCfg (some (.copy .rootLayer)) (Function.update (indicesHeldHistory n history) 10
        (indicesUnary rootLayer ++ none :: indicesUnary side)))
      (indicesCfg (some (.divide .root IndicesDivMod.main)) (Function.update (indicesHeldTail history side) 6
        (encodeSteinerUnaryDivMod (rootLayer,n))))
      (rootLayer + side + n + 3) := by
  let passive := indicesHeldHistory n history
  let output := Function.update passive 10 (indicesUnary rootLayer ++ none :: indicesUnary side)
  let body := Function.update passive 6 (none :: indicesUnary rootLayer)
  let separated := Function.update body 10 (indicesUnary side)
  let saved := Function.update body 14 (indicesUnary side)
  have frame : IndicesRun (indicesCfg (some (.copy .rootLayer)) output)
      (indicesCfg (some (.copy .saveSide)) separated) (rootLayer+1) := by
    refine indicesArrange (indicesCopyUnary .rootLayer rootLayer (none::indicesUnary side) output rfl rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons none) (List.append_nil _)
  have save : IndicesRun (indicesCfg (some (.copy .saveSide)) separated)
      (indicesCfg (some (.copy .restoreSize)) saved) (side+1) := by
    refine indicesArrange (indicesDrainUnary .saveSide side separated rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have restore : IndicesRun (indicesCfg (some (.copy .restoreSize)) saved)
      (indicesCfg (some (.divide .root IndicesDivMod.main)) (Function.update (indicesHeldTail history side) 6
        (encodeSteinerUnaryDivMod (rootLayer,n)))) (n+1) := by
    refine indicesArrange (indicesDrainUnary .restoreSize n saved rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  exact indicesWithin (indicesThen (indicesThen frame save) restore) (by omega)

private def indicesFinish (history side layer root : ℕ) :
    IndicesRun (indicesCfg (some (.copy .reverseAnswer)) (Function.update (indicesHeldTail history side) 10
        (indicesUnary layer ++ none :: indicesUnary root)))
      (indicesCfg none (Function.update indicesEmpty 16 (encodeSteinerUnaryForestRankDigits ⟨layer,root,side,history⟩)))
      (2*(layer+root) + history + side + 6) := by
  let front := indicesUnary layer ++ none :: indicesUnary root
  let heldSide := Function.update indicesEmpty 14 (indicesUnary side)
  let passive := indicesHeldTail history side
  let output := Function.update passive 10 front
  let reversed := Function.update passive 15 front.reverse
  let pending := Function.update indicesEmpty 15 front.reverse
  let withHistory := Function.update (Function.update heldSide 15 front.reverse) 16 (none :: indicesUnary history)
  let withSide := Function.update pending 16 (none :: (indicesUnary side ++ none :: indicesUnary history))
  have flip : IndicesRun (indicesCfg (some (.copy .reverseAnswer)) output)
      (indicesCfg (some (.copy .outputHistory)) reversed) (front.length+1) := by
    refine indicesArrange (indicesCopyAll .reverseAnswer front output rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have appendHistory : IndicesRun (indicesCfg (some (.copy .outputHistory)) reversed)
      (indicesCfg (some (.copy .outputSide)) withHistory) (history+1) := by
    refine indicesArrange (indicesDrainUnary .outputHistory history reversed rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons none) (List.append_nil _)
  have appendSide : IndicesRun (indicesCfg (some (.copy .outputSide)) withHistory)
      (indicesCfg (some (.copy .outputPrefix)) withSide) (side+1) := by
    refine indicesArrange (indicesDrainUnary .outputSide side withHistory rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  have emit : IndicesRun (indicesCfg (some (.copy .outputPrefix)) withSide)
      (indicesCfg none (Function.update indicesEmpty 16 (encodeSteinerUnaryForestRankDigits ⟨layer,root,side,history⟩)))
      (front.reverse.length+1) := by
    refine indicesArrange (indicesCopyAll .outputPrefix front.reverse withSide rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | simp [withSide,front,encodeSteinerUnaryForestRankDigits,indicesCopyMark,
      indicesDestination,indicesSource,Function.update,List.append_assoc,List.cons_append]
  rw [List.length_reverse] at emit
  have all := indicesThen (indicesThen (indicesThen flip appendHistory) appendSide) emit
  have frontLength : front.length = layer+root+1 := by
    simp only [front,indicesUnary,List.length_append,List.length_cons,List.length_replicate]
    omega
  exact indicesWithin all (by omega)

private theorem indicesInit (word : List IndicesSymbol) :
    initList steinerUnaryForestRankIndicesMachine word =
      indicesCfg (some (.copy .vertices)) (Function.update indicesEmpty 11 word) := by
  apply congrArg (indicesCfg (some (.copy .vertices)))
  funext i
  fin_cases i <;> rfl

private theorem indicesDone (word : List IndicesSymbol) :
    haltList steinerUnaryForestRankIndicesMachine word = indicesCfg none (Function.update indicesEmpty 16 word) := by
  apply congrArg (indicesCfg none)
  funext i
  fin_cases i <;> rfl

private theorem indicesInputLength (n base rank : ℕ) :
    (encodeSteinerUnaryForestRankIndices (n,base,rank)).length = n+base+rank+2 := by
  simp only [encodeSteinerUnaryForestRankIndices,indicesDivisionLength,indicesUnary,List.length_append,
    List.length_cons,List.length_replicate]
  omega

private theorem indicesQuotientRemainder_le (n d : ℕ) : n/d+n%d ≤ n := by
  cases d with
  | zero => simp
  | succ d =>
    have partition := Nat.div_add_mod n (d+1)
    rw [Nat.succ_mul] at partition
    omega

/-- All four numeric digits together use at most the original rank plus three separators. -/
theorem steinerUnaryForestRankIndicesAnswer_length_le (n base rank : ℕ) :
    (steinerUnaryForestRankIndicesAnswer (n,base,rank)).length ≤ rank+3 := by
  have first := indicesQuotientRemainder_le rank base
  have second := indicesQuotientRemainder_le (rank/base) 2
  have third := indicesQuotientRemainder_le (rank/base/2) n
  simp only [steinerUnaryForestRankIndicesAnswer,steinerForestRankIndices,encodeSteinerUnaryForestRankDigits,
    indicesUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The original unary frame is enough space for every output digit when the history block is positive. -/
theorem steinerUnaryForestRankIndicesAnswer_length_le_input (n base rank : ℕ) (positive : 0 < base) :
    (steinerUnaryForestRankIndicesAnswer (n,base,rank)).length ≤
      (encodeSteinerUnaryForestRankIndices (n,base,rank)).length := by
  rw [indicesInputLength]
  have size := steinerUnaryForestRankIndicesAnswer_length_le n base rank
  omega

/-- The native decoder computes all four numeric digits with a linear clock in its supplied unary frame. -/
noncomputable def steinerUnaryForestRankIndicesMachine_run (input : ℕ × ℕ × ℕ) :
    let word := encodeSteinerUnaryForestRankIndices input
    TM2OutputsInTime steinerUnaryForestRankIndicesMachine word (some (steinerUnaryForestRankIndicesAnswer input))
      (54*word.length+40) := by
  rcases input with ⟨n,base,rank⟩
  let X := (encodeSteinerUnaryForestRankIndices (n,base,rank)).length
  let upper := rank/base
  let history := rank%base
  let rootLayer := upper/2
  let side := upper%2
  let layer := rootLayer/n
  let root := rootLayer%n
  have sizeFrame : X = n+base+rank+2 := indicesInputLength n base rank
  have first : upper+history ≤ rank := indicesQuotientRemainder_le rank base
  have second : rootLayer+side ≤ upper := indicesQuotientRemainder_le upper 2
  have third : layer+root ≤ rootLayer := indicesQuotientRemainder_le rootLayer n
  have prepare := indicesPrepare n base rank
  have splitRank := indicesDivide .rank rank base (indicesHeldSize n) (by intro i; fin_cases i <;> rfl)
  have splitSide := indicesDivide .side upper 2 (indicesHeldHistory n history) (by intro i; fin_cases i <;> rfl)
  have splitRoot := indicesDivide .root rootLayer n (indicesHeldTail history side) (by intro i; fin_cases i <;> rfl)
  rw [indicesDivisionOutput] at splitRank splitSide splitRoot
  have feedSide := indicesFeedSide n upper history
  have feedRoot := indicesFeedRoot n history rootLayer side
  have finish := indicesFinish history side layer root
  have all := indicesThen (indicesThen (indicesThen prepare splitRank) feedSide) splitSide
  have all := indicesThen (indicesThen (indicesThen all feedRoot) splitRoot) finish
  change IndicesRun (initList _ _) (haltList _ _) _
  rw [indicesInit,indicesDone]
  apply indicesWithin all
  change n+2*(encodeSteinerUnaryDivMod (rank,base)).length+3
    + (16*(encodeSteinerUnaryDivMod (rank,base)).length+12) + (upper+history+2)
    + (16*(encodeSteinerUnaryDivMod (upper,2)).length+12) + (rootLayer+side+n+3)
    + (16*(encodeSteinerUnaryDivMod (rootLayer,n)).length+12)
    + (2*(layer+root)+history+side+6) ≤ 54*X+40
  simp only [indicesDivisionLength]
  omega

/-- The four-digit decoder has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestRankIndicesMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestRankIndices id steinerUnaryForestRankIndicesAnswer where
  tm := steinerUnaryForestRankIndicesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 54*Polynomial.X+Polynomial.C 40
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestRankIndicesMachine_run input

/-- The numeric digits of an actual forest vertex are exactly its fields and canonical history index. -/
theorem steinerForestRankIndices_index {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) :
    let body := (ofLex vertex).2
    steinerForestRankIndices n (heightLexBlockCount n h) (steinerForestNetworkIndex n h vertex).val =
      ⟨(ofLex vertex).1.val,(heightForestRoot body).val,if heightForestSide body then 1 else 0,
        (heightNodeLexIndex (Equiv.refl (Fin n)) h (heightForestHistory body)).val⟩ := by
  let body := (ofLex vertex).2
  let rank := (steinerForestNetworkIndex n h vertex).val
  let base := heightLexBlockCount n h
  let digits := steinerForestRankIndices n base rank
  let history := heightNodeLexIndex (Equiv.refl (Fin n)) h (heightForestHistory body)
  let side : ℕ := if heightForestSide body then 1 else 0
  have fields := steinerForestRankFields_index vertex
  dsimp only at fields
  rw [steinerForestRankFields_fromIndices] at fields
  have layer : digits.layer = (ofLex vertex).1.val := congrArg SteinerForestRankFields.layer fields
  have root : digits.root = (heightForestRoot body).val := congrArg SteinerForestRankFields.root fields
  have sameSide : (digits.side == 1) = heightForestSide body := congrArg SteinerForestRankFields.outward fields
  have sideBound : digits.side < 2 := Nat.mod_lt _ (by decide)
  have direction : digits.side = side := by
    by_cases one : digits.side = 1
    · have outward : heightForestSide body = true := by simpa [one] using sameSide.symm
      simp [side,outward,one]
    · have zero : digits.side = 0 := by omega
      have inward : heightForestSide body = false := by simpa [zero] using sameSide.symm
      simp [side,inward,zero]
  have shape : rank = history.val+base*(side+2*((heightForestRoot body).val+n*(ofLex vertex).1.val)) := by
    change (steinerForestNetworkIndex n h vertex).val = _
    rw [steinerForestNetworkIndex_value]
    change history.val+base*side+(2*base)*(heightForestRoot body).val+(n*(2*base))*(ofLex vertex).1.val = _
    ring
  have historyIndex : digits.history = history.val := by
    change rank%base = history.val
    rw [shape,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt history.isLt]
  change digits = _
  calc
    digits = ⟨digits.layer,digits.root,digits.side,digits.history⟩ := by cases digits; rfl
    _ = _ := by rw [layer,root,direction,historyIndex]

/-- A bounded original forest rank gives a unary frame of polynomial size at fixed tree height. -/
theorem encodeSteinerUnaryForestRankIndices_index_length_le {n h : ℕ} (index : Fin (steinerForestNetworkSize n h)) :
    (encodeSteinerUnaryForestRankIndices (n,heightLexBlockCount n h,index.val)).length ≤
      n+(6*n+1)*(n+1)^h+2 := by
  rw [indicesInputLength,add_mul,one_mul]
  have rankSize := index.isLt.trans_le (steinerForestNetworkSize_le n h)
  have blockSize := heightLexBlockCount_le_pow n h
  omega

/-- On a valid forest index, the native output gives the original vertex and its bounded history rank. -/
noncomputable def steinerUnaryForestRankIndicesMachine_run_index {n h : ℕ}
    (index : Fin (steinerForestNetworkSize n h)) :
    let word := encodeSteinerUnaryForestRankIndices (n,heightLexBlockCount n h,index.val)
    let vertex := (steinerForestNetworkIndex n h).symm index
    let body := (ofLex vertex).2
    TM2OutputsInTime steinerUnaryForestRankIndicesMachine word
      (some (encodeSteinerUnaryForestRankDigits
        ⟨(ofLex vertex).1.val,(heightForestRoot body).val,if heightForestSide body then 1 else 0,
          (heightNodeLexIndex (Equiv.refl (Fin n)) h (heightForestHistory body)).val⟩))
      (54*word.length+40) := by
  let vertex := (steinerForestNetworkIndex n h).symm index
  have matchDigits := steinerForestRankIndices_index vertex
  dsimp only [vertex] at matchDigits
  rw [Equiv.apply_symm_apply] at matchDigits
  have run := steinerUnaryForestRankIndicesMachine_run (n,heightLexBlockCount n h,index.val)
  simpa only [steinerUnaryForestRankIndicesAnswer,matchDigits] using run

end OnlineReachabilityPreservers
