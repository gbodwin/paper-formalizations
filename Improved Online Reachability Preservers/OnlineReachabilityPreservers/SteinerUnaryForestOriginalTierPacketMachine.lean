import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRankedTierMachine

/-! Assemble both encoded copies of one leg from its single coordinate word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalTierPacketWorker := SteinerForestOriginalRankedTierSymbol
private abbrev OriginalTierPacketCoord := SteinerSeedLowCellLookupSymbol

private def tierPacketFrameWire (token : SteinerForestRankedTierFrameSymbol) : OriginalTierPacketWorker :=
  Sum.inr (Sum.inl token)

private def tierPacketJoinWire (token : SteinerForestRankedDrawJoinSymbol) : OriginalTierPacketWorker :=
  tierPacketFrameWire (Sum.inr (Sum.inr token))

private def tierPacketDrawWire : SteinerForestOriginalRankedDrawSymbol → OriginalTierPacketWorker
  | .inl packet => tierPacketJoinWire packet
  | .inr item => Sum.inr (Sum.inr item)

private def tierPacketAddressTag : OriginalTierPacketCoord → SteinerForestOriginalRankedDrawSymbol
  | .inr (.inr (.inl false)) => Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))
  | .inr (.inr (.inr (.inr token))) => Sum.inl (Sum.inr (Sum.inl (Sum.inr token)))
  | token => Sum.inr (Sum.inl token)

private def tierPacketAddressWire : OriginalTierPacketCoord → OriginalTierPacketWorker := tierPacketDrawWire ∘ tierPacketAddressTag

private def tierPacketSeedWire (token : SteinerForestSeedLegLookupSymbol) : OriginalTierPacketWorker :=
  tierPacketJoinWire (Sum.inr (Sum.inr (Sum.inr token)))

private def tierPacketSeedCoordinate (token : OriginalTierPacketCoord) : OriginalTierPacketWorker := tierPacketSeedWire (Sum.inr token)
private def tierPacketDivider : OriginalTierPacketWorker := tierPacketDrawWire (Sum.inr (Sum.inr ()))

/-- The fixed portion preceding the first copy of the coordinates. -/
def steinerForestOriginalTierPacketHead {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) : List SteinerForestOriginalRankedTierSymbol :=
  (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map
    (fun atom => tierPacketFrameWire (Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))))++
    [tierPacketFrameWire (Sum.inl ()),Sum.inl ()]++
    ((encodeSteinerUnaryGraphHopCodes graph).map steinerForestSeedQueryDimensionWire).map tierPacketAddressWire++
    [tierPacketAddressWire (Sum.inl ())]

/-- The fixed portion after the second copy, including the original finite fair tape. -/
def steinerForestOriginalTierPacketTail {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) : List SteinerForestOriginalRankedTierSymbol :=
  tierPacketSeedWire (Sum.inl ())::(encodeSteinerUnaryGraphSeedStart graph tape).map (tierPacketSeedWire ∘ Sum.inr ∘ Sum.inr)

/-- One coordinate word is installed at both places expected by the native tier worker. -/
def steinerForestOriginalTierPacket (head : List SteinerForestOriginalRankedTierSymbol) (coordinates : List SteinerSeedLowCellLookupSymbol)
    (tail : List SteinerForestOriginalRankedTierSymbol) : List SteinerForestOriginalRankedTierSymbol :=
  head++coordinates.map tierPacketAddressWire++tierPacketDivider::(coordinates.map tierPacketSeedCoordinate++tail)

/-- The assembled packet is the exact original solver input, byte for byte. -/
theorem steinerForestOriginalTierPacket_eq {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    steinerForestOriginalTierPacket (steinerForestOriginalTierPacketHead h graph arrivals) (encodeSteinerForestSeedLegCoordinates coords)
      (steinerForestOriginalTierPacketTail graph tape) = encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords := by
  simp only [steinerForestOriginalTierPacket,steinerForestOriginalTierPacketHead,steinerForestOriginalTierPacketTail,
    encodeSteinerUnaryForestOriginalRankedTier,encodeSteinerUnaryForestOriginalRankedDraw,encodeSteinerUnaryForestOriginalCopiedAddress,
    encodeSteinerUnaryForestOriginalSeedReply,encodeSteinerUnaryForestOriginalSeedLeg,List.map_append,List.map_cons,List.map_map,
    List.append_assoc,List.cons_append,List.nil_append]
  change _ =
    ((encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map
      (fun atom => tierPacketFrameWire (Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))))++[tierPacketFrameWire (Sum.inl ())])++
    Sum.inl ()::(((encodeSteinerUnaryGraphHopCodes graph).map steinerForestSeedQueryDimensionWire).map tierPacketAddressWire++
      tierPacketAddressWire (Sum.inl ())::((encodeSteinerForestSeedLegCoordinates coords).map tierPacketAddressWire++tierPacketDivider::(
        ((encodeSteinerForestSeedLegCoordinates coords).map Sum.inr).map tierPacketSeedWire++tierPacketSeedWire (Sum.inl ())::
          ((encodeSteinerUnaryGraphSeedStart graph tape).map (Sum.inr ∘ Sum.inr)).map tierPacketSeedWire)))
  simp only [List.map_map,List.append_assoc,List.cons_append,List.nil_append]
  rfl

/-- Untouched tier-worker symbols and standalone coordinates occupy different arms. -/
abbrev SteinerForestOriginalTierPacketSymbol := Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)

/-- A packet supplies the two fixed portions and one copy of the raw leg coordinates. -/
structure SteinerForestOriginalTierPacketInput where
  head : List SteinerForestOriginalRankedTierSymbol
  coordinates : List SteinerSeedLowCellLookupSymbol
  tail : List SteinerForestOriginalRankedTierSymbol
  deriving DecidableEq

private abbrev TierPacketSymbol := SteinerForestOriginalTierPacketSymbol
private def tierPacketBoundary : TierPacketSymbol := Sum.inl ()
private def tierPacketWire (token : OriginalTierPacketWorker) : TierPacketSymbol := Sum.inr (Sum.inl token)
private def tierPacketCoordinateWire (token : OriginalTierPacketCoord) : TierPacketSymbol := Sum.inr (Sum.inr token)
private def tierPacketReadCoordinate : TierPacketSymbol → Option OriginalTierPacketCoord
  | .inr (.inr token) => some token
  | _ => none

/-- Frame both fixed words around the single coordinate word. -/
def encodeSteinerForestOriginalTierPacket (input : SteinerForestOriginalTierPacketInput) : List SteinerForestOriginalTierPacketSymbol :=
  input.head.map tierPacketWire++tierPacketBoundary::(input.coordinates.map tierPacketCoordinateWire++tierPacketBoundary::input.tail.map tierPacketWire)

/-- The assembled worker frame in the output alphabet. -/
def steinerUnaryForestOriginalTierPacketAnswer (input : SteinerForestOriginalTierPacketInput) : List SteinerForestOriginalTierPacketSymbol :=
  (steinerForestOriginalTierPacket input.head input.coordinates input.tail).map tierPacketWire

/-- The input uses only actual graph and arrival words, the original fair tape, and one leg. -/
def steinerForestOriginalTierPacketInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : SteinerForestOriginalTierPacketInput :=
  ⟨steinerForestOriginalTierPacketHead h graph arrivals,encodeSteinerForestSeedLegCoordinates coords,
    steinerForestOriginalTierPacketTail graph tape⟩

private inductive TierPacketMove where
  | head | restoreSeed | appendSeed | tail | finish
  deriving DecidableEq

private instance : Fintype TierPacketMove where
  elems := {.head,.restoreSeed,.appendSeed,.tail,.finish}
  complete phase := by cases phase <;> decide

private inductive TierPacketLabel where
  | move (phase : TierPacketMove) | coordinates
  deriving Fintype

private abbrev TierPacketRegister := Option TierPacketSymbol
private abbrev TierPacketProgram := StackMachineTag.Program (Fin 5) TierPacketSymbol TierPacketLabel TierPacketRegister

private def tierPacketMove (source destination : Fin 5) (apart : source ≠ destination) (delimiter : Option TierPacketSymbol)
    (phase : TierPacketMove) (after : Option TierPacketLabel) : StackPrefixMove (Fin 5) TierPacketSymbol TierPacketLabel TierPacketRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def tierPacketTransfer : TierPacketMove → StackPrefixMove (Fin 5) TierPacketSymbol TierPacketLabel TierPacketRegister
  | .head => tierPacketMove 0 1 (by decide) (some tierPacketBoundary) .head (some .coordinates)
  | .restoreSeed => tierPacketMove 2 3 (by decide) none .restoreSeed (some (.move .appendSeed))
  | .appendSeed => tierPacketMove 3 1 (by decide) none .appendSeed (some (.move .tail))
  | .tail => tierPacketMove 0 1 (by decide) none .tail (some (.move .finish))
  | .finish => tierPacketMove 1 4 (by decide) none .finish none

private def tierPacketSeen (register : TierPacketRegister) : Option OriginalTierPacketCoord := register.bind tierPacketReadCoordinate
private def tierPacketNext (label : TierPacketLabel) : TierPacketProgram := load (fun _ => none) (goto fun _ => label)

private def tierPacketProgram : TierPacketLabel → TierPacketProgram
  | .move part => (tierPacketTransfer part).code
  | .coordinates => pop 0 (fun _ seen => seen) <|
      branch (fun r => (tierPacketSeen r).isSome)
        (push 1 (fun r => tierPacketWire (tierPacketAddressWire ((tierPacketSeen r).getD default)))
          (push 2 (fun r => tierPacketWire (tierPacketSeedCoordinate ((tierPacketSeen r).getD default))) (tierPacketNext .coordinates)))
        (push 1 (fun _ => tierPacketWire tierPacketDivider) (tierPacketNext (.move .restoreSeed)))

/-- This native adapter produces both differently tagged copies of each coordinate. -/
abbrev steinerUnaryForestOriginalTierPacketMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := TierPacketSymbol
  Λ := TierPacketLabel
  σ := TierPacketRegister
  m := tierPacketProgram
  initialState := none
  main := .move .head

private abbrev TierPacketHost := steinerUnaryForestOriginalTierPacketMachine

private def tierPacketTapes (input assembled seed copy out : List TierPacketSymbol) : Fin 5 → List TierPacketSymbol := ![input,assembled,seed,copy,out]

private def tierPacketCfg (label : Option TierPacketLabel) (input assembled seed copy out : List TierPacketSymbol) : TierPacketHost.Cfg :=
  ⟨label,none,tierPacketTapes input assembled seed copy out⟩

private abbrev TierPacketRun (a b : TierPacketHost.Cfg) (time : ℕ) := EvalsToInTime TierPacketHost.step a (some b) time

private def tierPacketThen {a b c : TierPacketHost.Cfg} {x y : ℕ}
    (first : TierPacketRun a b x) (second : TierPacketRun b c y) : TierPacketRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def tierPacketTick (label : TierPacketLabel) (tapes : Fin 5 → List TierPacketSymbol) (after : TierPacketHost.Cfg)
    (step : TM2.stepAux (tierPacketProgram label) none tapes = after) : TierPacketRun ⟨some label,none,tapes⟩ after 1 :=
  ⟨⟨1,congrArg some step⟩,le_rfl⟩

private def tierPacketReadHead (head : List OriginalTierPacketWorker) (tail : List TierPacketSymbol) :
    let word := head.map tierPacketWire
    TierPacketRun (tierPacketCfg (some (.move .head)) (word++tierPacketBoundary::tail) [] [] [] [])
      (tierPacketCfg (some .coordinates) tail word.reverse [] [] []) (word.length+1) := by
  let word := head.map tierPacketWire
  let original := tierPacketTapes (word++tierPacketBoundary::tail) [] [] [] []
  have allowed (token : TierPacketSymbol) (inWord : token ∈ word) : (tierPacketTransfer .head).accept (some token) = true := by
    obtain ⟨worker,_,rfl⟩ := List.mem_map.mp inWord
    rfl
  have run := (tierPacketTransfer .head).run (host := tierPacketProgram) rfl word (tierPacketBoundary::tail) original rfl allowed rfl
  have output : (tierPacketTransfer .head).afterTapes word (tierPacketBoundary::tail) original = tierPacketTapes tail word.reverse [] [] [] := by
    change Function.update (Function.update original 1 ([]++word.reverse++[])) 0 tail = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [output] at run
  exact run

private def tierPacketReadCoordinates (coords : List OriginalTierPacketCoord) (tail assembled seed : List TierPacketSymbol) :
    TierPacketRun (tierPacketCfg (some .coordinates) (coords.map tierPacketCoordinateWire++tierPacketBoundary::tail) assembled seed [] [])
      (tierPacketCfg (some (.move .restoreSeed)) tail
        (tierPacketWire tierPacketDivider::((coords.map (tierPacketWire ∘ tierPacketAddressWire)).reverse++assembled))
        ((coords.map (tierPacketWire ∘ tierPacketSeedCoordinate)).reverse++seed) [] []) (coords.length+1) := by
  induction coords generalizing assembled seed with
  | nil =>
    refine tierPacketTick .coordinates _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (TierPacketLabel.move .restoreSeed)) none)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    let remainder := rest.map tierPacketCoordinateWire++tierPacketBoundary::tail
    let address := tierPacketWire (tierPacketAddressWire token)
    let seedWord := tierPacketWire (tierPacketSeedCoordinate token)
    have tick : TierPacketRun (tierPacketCfg (some .coordinates) (tierPacketCoordinateWire token::remainder) assembled seed [] [])
        (tierPacketCfg (some .coordinates) remainder (address::assembled) (seedWord::seed) [] []) 1 := by
      refine tierPacketTick .coordinates _ _ ?_
      apply congrArg (TM2.Cfg.mk (some TierPacketLabel.coordinates) none)
      funext slot
      fin_cases slot <;> rfl
    have run := tierPacketThen tick (ih (address::assembled) (seedWord::seed))
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def tierPacketTransferWhole (phase : TierPacketMove) (word : List TierPacketSymbol) (a b : Fin 5 → List TierPacketSymbol)
    (noneAtEnd : (tierPacketTransfer phase).delimiter = none) (shape : a (tierPacketTransfer phase).source = word)
    (output : (tierPacketTransfer phase).afterTapes word [] a = b) :
    TierPacketRun ⟨some (.move phase),none,a⟩ ⟨(tierPacketTransfer phase).after,none,b⟩ (word.length+1) := by
  let part := tierPacketTransfer phase
  have active : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = none := by cases phase <;> rfl
  have code : tierPacketProgram part.again = part.code := by rw [active]; rfl
  have moved := part.runAll (host := tierPacketProgram) code word a shape noneAtEnd
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at moved
  exact moved

private theorem tierPacketInputSize (input : SteinerForestOriginalTierPacketInput) :
    (encodeSteinerForestOriginalTierPacket input).length = input.head.length+input.coordinates.length+input.tail.length+2 := by
  simp only [encodeSteinerForestOriginalTierPacket,List.length_append,List.length_cons,List.length_map]
  omega

private theorem tierPacketAnswerSize (input : SteinerForestOriginalTierPacketInput) :
    (steinerUnaryForestOriginalTierPacketAnswer input).length = input.head.length+2*input.coordinates.length+input.tail.length+1 := by
  simp only [steinerUnaryForestOriginalTierPacketAnswer,steinerForestOriginalTierPacket,List.length_map,List.length_append,List.length_cons]
  omega

/-- The adapter assembles the original worker frame in linear time. -/
def steinerUnaryForestOriginalTierPacketMachine_run (input : SteinerForestOriginalTierPacketInput) :
    let raw := encodeSteinerForestOriginalTierPacket input
    TM2OutputsInTime steinerUnaryForestOriginalTierPacketMachine raw (some (steinerUnaryForestOriginalTierPacketAnswer input)) (5*raw.length) := by
  let raw := encodeSteinerForestOriginalTierPacket input
  let out := steinerUnaryForestOriginalTierPacketAnswer input
  let head := input.head.map tierPacketWire
  let rest := input.tail.map tierPacketWire
  let coordinates := input.coordinates.map tierPacketCoordinateWire
  let address := input.coordinates.map (tierPacketWire ∘ tierPacketAddressWire)
  let seed := input.coordinates.map (tierPacketWire ∘ tierPacketSeedCoordinate)
  let first := tierPacketWire tierPacketDivider::(address.reverse++head.reverse)
  let assembled := seed.reverse++first
  let all := rest.reverse++assembled
  let afterCoords := tierPacketTapes rest first seed.reverse [] []
  let afterRestore := tierPacketTapes rest first [] seed []
  let afterSeed := tierPacketTapes rest assembled [] [] []
  let afterTail := tierPacketTapes [] all [] [] []
  have read := tierPacketReadHead input.head (coordinates++tierPacketBoundary::rest)
  have encode := tierPacketReadCoordinates input.coordinates rest head.reverse []
  rw [List.append_nil] at encode
  have restore := tierPacketTransferWhole .restoreSeed seed.reverse afterCoords afterRestore rfl rfl (by
    change Function.update (Function.update afterCoords 3 ([]++seed.reverse.reverse++[])) 2 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have addSeed := tierPacketTransferWhole .appendSeed seed afterRestore afterSeed rfl rfl (by
    change Function.update (Function.update afterRestore 1 ([]++seed.reverse++first)) 3 [] = _
    simp only [List.nil_append]
    funext slot
    fin_cases slot <;> rfl)
  have addTail := tierPacketTransferWhole .tail rest afterSeed afterTail rfl rfl (by
    change Function.update (Function.update afterSeed 1 ([]++rest.reverse++assembled)) 0 [] = _
    simp only [List.nil_append]
    funext slot
    fin_cases slot <;> rfl)
  have exactOutput : all.reverse = out := by
    simp only [all,assembled,first,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
      List.cons_append,List.nil_append,out,steinerUnaryForestOriginalTierPacketAnswer,steinerForestOriginalTierPacket,
      List.map_append,List.map_map,List.map_cons]
    rfl
  have finish := tierPacketTransferWhole .finish all afterTail (tierPacketTapes [] [] [] [] out) rfl rfl (by
    change Function.update (Function.update afterTail 4 ([]++all.reverse++[])) 1 [] = _
    simp only [List.nil_append,List.append_nil,exactOutput]
    funext slot
    fin_cases slot <;> rfl)
  have run := tierPacketThen (tierPacketThen (tierPacketThen (tierPacketThen (tierPacketThen read encode) restore) addSeed) addTail) finish
  have start : tierPacketCfg (some (.move .head)) raw [] [] [] [] = initList TierPacketHost raw := by
    apply congrArg (TM2.Cfg.mk (some (TierPacketLabel.move .head)) none)
    funext slot
    fin_cases slot <;> rfl
  have done : tierPacketCfg none [] [] [] [] out = haltList TierPacketHost out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change TierPacketRun (tierPacketCfg (some (.move .head)) raw [] [] [] []) (tierPacketCfg none [] [] [] [] out) _ at run
  rw [start,done] at run
  have original : raw.length = input.head.length+input.coordinates.length+input.tail.length+2 := tierPacketInputSize input
  have allLength : all.length = input.head.length+2*input.coordinates.length+input.tail.length+1 := by
    have size := congrArg List.length exactOutput
    rw [List.length_reverse] at size
    exact size.trans (tierPacketAnswerSize input)
  change TM2OutputsInTime TierPacketHost raw (some out) (5*raw.length)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change head.length+1+(input.coordinates.length+1)+(seed.reverse.length+1)+(seed.length+1)+(rest.length+1)+(all.length+1) ≤ 5*raw.length
  simp only [head,seed,rest,List.length_reverse,List.length_map]
  omega

/-- The native frame output at the original input is the exact input of the tier solver. -/
def steinerUnaryForestOriginalTierPacketMachine_run_original {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    let input := steinerForestOriginalTierPacketInput h graph arrivals tape coords
    let raw := encodeSteinerForestOriginalTierPacket input
    let worker := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
    TM2OutputsInTime steinerUnaryForestOriginalTierPacketMachine raw (some (worker.map tierPacketWire)) (5*raw.length) := by
  intro input raw worker
  have run := steinerUnaryForestOriginalTierPacketMachine_run input
  change TM2OutputsInTime steinerUnaryForestOriginalTierPacketMachine raw
    (some ((steinerForestOriginalTierPacket (steinerForestOriginalTierPacketHead h graph arrivals) (encodeSteinerForestSeedLegCoordinates coords)
      (steinerForestOriginalTierPacketTail graph tape)).map tierPacketWire)) _ at run
  rw [steinerForestOriginalTierPacket_eq] at run
  exact run

noncomputable def steinerUnaryForestOriginalTierPacketMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerForestOriginalTierPacket id steinerUnaryForestOriginalTierPacketAnswer where
  tm := steinerUnaryForestOriginalTierPacketMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_C_mul,Polynomial.eval_X] using steinerUnaryForestOriginalTierPacketMachine_run input

/-- The second copy of the leg adds at most the length of the input. -/
theorem steinerUnaryForestOriginalTierPacketAnswer_length_le (input : SteinerForestOriginalTierPacketInput) :
    (steinerUnaryForestOriginalTierPacketAnswer input).length ≤ 2*(encodeSteinerForestOriginalTierPacket input).length := by
  rw [tierPacketAnswerSize,tierPacketInputSize]
  omega

end OnlineReachabilityPreservers
