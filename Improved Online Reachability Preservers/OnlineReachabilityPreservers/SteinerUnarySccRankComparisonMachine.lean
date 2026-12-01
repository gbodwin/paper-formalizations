import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerUnarySccProjectedArcsMachine

/-! Compare two unary vertex ranks using the exact native bit comparison. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccRankComparisonSymbol := SteinerGraphSeedStartSymbol
private abbrev SccRankComparisonWord := List SccRankComparisonSymbol
private abbrev SccRankComparisonChild := steinerBinaryComparisonMachine
private def sccRankComparisonTally : SccRankComparisonSymbol := steinerGraphSeedWordSymbol (some true)
private def sccRankComparisonEnd : SccRankComparisonSymbol := steinerGraphSeedWordSymbol none
private abbrev sccRankComparisonTallies (rank : ℕ) := List.replicate rank sccRankComparisonTally

/-- Two complete unary ranks precede the untouched following word. -/
def encodeSteinerUnarySccRankComparison (left right : ℕ) (suffix : SccRankComparisonWord) :
    SccRankComparisonWord :=
  sccRankComparisonTallies left++sccRankComparisonEnd::(sccRankComparisonTallies right++sccRankComparisonEnd::suffix)

/-- The first flag is strict numeric order, and the second is equality. -/
def steinerUnarySccRankComparisonReply (left right : ℕ) : SccRankComparisonWord :=
  [steinerGraphSeedWordSymbol (some (decide (left<right))),steinerGraphSeedWordSymbol (some (decide (left=right)))]

private theorem sccRankComparisonMono : StrictMono (fun rank => binaryWordValue (List.replicate rank true)) := by
  apply strictMono_nat_of_lt_succ
  intro rank
  simp only [List.replicate_succ,binaryWordValue]
  change binaryWordValue (List.replicate rank true) < 1+2*binaryWordValue (List.replicate rank true)
  omega

private theorem sccRankComparisonReplyBits (left right : ℕ) :
    (steinerBinaryComparisonOutput (List.replicate left true,List.replicate right true)).map steinerGraphSeedWordSymbol =
      steinerUnarySccRankComparisonReply left right := by
  have order : binaryWordValue (List.replicate left true) < binaryWordValue (List.replicate right true) ↔ left<right :=
    sccRankComparisonMono.lt_iff_lt
  have equality : List.replicate left true = List.replicate right true ↔ left=right := by
    constructor
    · intro same
      simpa only [List.length_replicate] using congrArg List.length same
    · intro same
      rw [same]
  simp only [steinerBinaryComparisonOutput_spec,order,equality,List.map_cons,
    List.map_nil,steinerUnarySccRankComparisonReply]

private instance : DecidableEq SccRankComparisonSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccRankComparisonSymbol := steinerUnarySccProjectedArcsMachine.Γk₀Fin
private instance : Fintype SccRankComparisonChild.σ := SccRankComparisonChild.σFin

private inductive SccRankComparisonLabel where
  | readLeft | readRight | mark | placeLeft
  | compare (state : SccRankComparisonChild.Λ)
  | finish
  deriving Fintype

private abbrev SccRankComparisonRegister := Option SccRankComparisonSymbol × SccRankComparisonChild.σ
private abbrev SccRankComparisonCode :=
  StackMachineTag.Program (Fin 5) SccRankComparisonSymbol SccRankComparisonLabel SccRankComparisonRegister
private def sccRankComparisonInitial : SccRankComparisonRegister := (none,SccRankComparisonChild.initialState)
private def sccRankComparisonRecord (seen : Option SccRankComparisonSymbol) : SccRankComparisonRegister :=
  (seen,SccRankComparisonChild.initialState)
private def sccRankComparisonNext (label : SccRankComparisonLabel) : SccRankComparisonCode :=
  load (fun _ => sccRankComparisonInitial) (goto fun _ => label)

private def sccRankComparisonSlots : Fin 3 ↪ Fin 5 where
  toFun i := ⟨i.val+1,by omega⟩
  inj' := by
    intro a b equal
    have same := congrArg (Fin.val : Fin 5 → ℕ) equal
    exact Fin.ext (Nat.add_right_cancel same)

private def sccRankComparisonTag : StackMachineTag (Option Bool) SccRankComparisonSymbol
    SccRankComparisonChild.Λ SccRankComparisonLabel SccRankComparisonChild.σ SccRankComparisonRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr symbol)) => some symbol
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccRankComparisonMove (source destination : Fin 5) (apart : source ≠ destination)
    (stop : Option SccRankComparisonSymbol) (again after : SccRankComparisonLabel) :
    StackPrefixMove (Fin 5) SccRankComparisonSymbol SccRankComparisonLabel SccRankComparisonRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := again
  after := some after
  initial := sccRankComparisonInitial
  record := sccRankComparisonRecord
  read := Prod.fst
  read_record _ := rfl

private def sccRankComparisonReadLeft :=
  sccRankComparisonMove 0 4 (by decide) (some sccRankComparisonEnd) .readLeft .readRight
private def sccRankComparisonReadRight :=
  sccRankComparisonMove 0 1 (by decide) (some sccRankComparisonEnd) .readRight .mark
private def sccRankComparisonPlaceLeft :=
  sccRankComparisonMove 4 1 (by decide) none .placeLeft (.compare SccRankComparisonChild.main)

private def sccRankComparisonProgram : SccRankComparisonLabel → SccRankComparisonCode
  | .readLeft => sccRankComparisonReadLeft.code
  | .readRight => sccRankComparisonReadRight.code
  | .mark => push 1 (fun _ => sccRankComparisonEnd) (sccRankComparisonNext .placeLeft)
  | .placeLeft => sccRankComparisonPlaceLeft.code
  | .compare state => StackIndexEmbedding.statement sccRankComparisonSlots
      (sccRankComparisonTag.returningStatement .finish (SccRankComparisonChild.m state))
  | .finish => load (fun _ => sccRankComparisonInitial) halt

/-- Test the order and equality of two ranks while preserving the following word. -/
abbrev steinerUnarySccRankComparisonMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ _ := SccRankComparisonSymbol
  Λ := SccRankComparisonLabel
  σ := SccRankComparisonRegister
  main := .readLeft
  initialState := sccRankComparisonInitial
  m := sccRankComparisonProgram

private abbrev SccRankComparisonHost := steinerUnarySccRankComparisonMachine
private abbrev SccRankComparisonTapes := Fin 5 → SccRankComparisonWord
private def sccRankComparisonTapes (live query left : SccRankComparisonWord) : SccRankComparisonTapes :=
  ![live,query,[],[],left]
private def sccRankComparisonCfg (label : Option SccRankComparisonLabel) (live query left : SccRankComparisonWord) :
    SccRankComparisonHost.Cfg :=
  ⟨label,sccRankComparisonInitial,sccRankComparisonTapes live query left⟩

private abbrev SccRankComparisonRun (first last : SccRankComparisonHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccRankComparisonHost.step first (some last) ticks

/-- The two comparison flags are on tape one and the unconsumed input on tape zero. -/
def steinerUnarySccRankComparisonHalted (suffix flags : SccRankComparisonWord) :
    steinerUnarySccRankComparisonMachine.Cfg :=
  sccRankComparisonCfg none suffix flags []

private def sccRankComparisonOne {first last : SccRankComparisonHost.Cfg}
    (step : SccRankComparisonHost.step first = some last) : SccRankComparisonRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccRankComparisonThen {first middle last : SccRankComparisonHost.Cfg} {x y : ℕ}
    (before : SccRankComparisonRun first middle x) (after : SccRankComparisonRun middle last y) :
    SccRankComparisonRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccRankComparisonSetLive (live query left word : SccRankComparisonWord) :
    Function.update (sccRankComparisonTapes live query left) 0 word = sccRankComparisonTapes word query left := by
  funext i
  fin_cases i <;> rfl

private theorem sccRankComparisonSetQuery (live query left word : SccRankComparisonWord) :
    Function.update (sccRankComparisonTapes live query left) 1 word = sccRankComparisonTapes live word left := by
  funext i
  fin_cases i <;> rfl

private theorem sccRankComparisonSetLeft (live query left word : SccRankComparisonWord) :
    Function.update (sccRankComparisonTapes live query left) 4 word = sccRankComparisonTapes live query word := by
  funext i
  fin_cases i <;> rfl

private def sccRankComparisonFrame (left right : ℕ) (suffix : SccRankComparisonWord) :
    SccRankComparisonRun (initList SccRankComparisonHost (encodeSteinerUnarySccRankComparison left right suffix))
      (sccRankComparisonCfg (some (.compare SccRankComparisonChild.main)) suffix
        (sccRankComparisonTallies left++sccRankComparisonEnd::sccRankComparisonTallies right) [])
      (2*left+right+4) := by
  let lhs := sccRankComparisonTallies left
  let rhs := sccRankComparisonTallies right
  let afterLeft := rhs++sccRankComparisonEnd::suffix
  let input := encodeSteinerUnarySccRankComparison left right suffix
  let initial := sccRankComparisonTapes input [] []
  have start : initList SccRankComparisonHost input = sccRankComparisonCfg (some .readLeft) input [] [] := by
    apply congrArg (fun tapes : SccRankComparisonTapes =>
      (⟨some .readLeft,sccRankComparisonInitial,tapes⟩ : SccRankComparisonHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have readLeft := sccRankComparisonReadLeft.runUnary (host := sccRankComparisonProgram) rfl sccRankComparisonTally
    left (sccRankComparisonEnd::afterLeft) initial rfl rfl rfl
  change SccRankComparisonRun (sccRankComparisonCfg (some .readLeft) input [] [])
    ⟨some .readRight,sccRankComparisonInitial,Function.update (Function.update initial 4 ([]++lhs.reverse++[]))
      0 afterLeft⟩ (left+1) at readLeft
  have reverseLeft : lhs.reverse = lhs := List.reverse_replicate
  have reverseRight : rhs.reverse = rhs := List.reverse_replicate
  simp only [initial,List.nil_append,List.append_nil,reverseLeft,sccRankComparisonSetLeft,sccRankComparisonSetLive] at readLeft
  let rightTapes := sccRankComparisonTapes afterLeft [] lhs
  have readRight := sccRankComparisonReadRight.runUnary (host := sccRankComparisonProgram) rfl sccRankComparisonTally
    right (sccRankComparisonEnd::suffix) rightTapes rfl rfl rfl
  change SccRankComparisonRun (sccRankComparisonCfg (some .readRight) afterLeft [] lhs)
    ⟨some .mark,sccRankComparisonInitial,Function.update (Function.update rightTapes 1 ([]++rhs.reverse++[])) 0 suffix⟩
    (right+1) at readRight
  simp only [rightTapes,List.nil_append,List.append_nil,reverseRight,sccRankComparisonSetQuery,sccRankComparisonSetLive] at readRight
  have marked : SccRankComparisonRun (sccRankComparisonCfg (some .mark) suffix rhs lhs)
      (sccRankComparisonCfg (some .placeLeft) suffix (sccRankComparisonEnd::rhs) lhs) 1 := by
    apply sccRankComparisonOne
    change some (⟨some .placeLeft,sccRankComparisonInitial,
      Function.update (sccRankComparisonTapes suffix rhs lhs) 1 (sccRankComparisonEnd::rhs)⟩ :
      SccRankComparisonHost.Cfg) = _
    rw [sccRankComparisonSetQuery]
    rfl
  let placement := sccRankComparisonTapes suffix (sccRankComparisonEnd::rhs) lhs
  have placed := sccRankComparisonPlaceLeft.runAll (host := sccRankComparisonProgram) rfl lhs placement rfl rfl
  change SccRankComparisonRun (sccRankComparisonCfg (some .placeLeft) suffix (sccRankComparisonEnd::rhs) lhs)
    ⟨some (.compare SccRankComparisonChild.main),sccRankComparisonInitial,
      Function.update (Function.update placement 1 ([]++lhs.reverse++sccRankComparisonEnd::rhs)) 4 []⟩ (lhs.length+1) at placed
  have leftLength : lhs.length = left := List.length_replicate
  simp only [placement,List.nil_append,reverseLeft,leftLength,sccRankComparisonSetQuery,sccRankComparisonSetLeft] at placed
  have run := sccRankComparisonThen (sccRankComparisonThen (sccRankComparisonThen readLeft readRight) marked) placed
  have time : left+1+(right+1)+1+(left+1) = 2*left+right+4 := by omega
  rw [time] at run
  rw [start]
  exact run

private theorem sccRankComparisonMountedTapes (suffix query : SccRankComparisonWord)
    (tapes : Fin 3 → List (Option Bool))
    (shape : ∀ i, (tapes i).map steinerGraphSeedWordSymbol = if i=0 then query else []) :
    StackIndexEmbedding.tapesAt sccRankComparisonSlots (fun i => (tapes i).map steinerGraphSeedWordSymbol)
        (sccRankComparisonTapes suffix [] []) =
      sccRankComparisonTapes suffix query [] := by
  funext port
  by_cases mounted : ∃ i, sccRankComparisonSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccRankComparisonSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notQuery : port ≠ 1 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases port <;> first | rfl | exact (notQuery rfl).elim

private noncomputable def sccRankComparisonRunChild (left right : ℕ) (suffix : SccRankComparisonWord) :
    let query := sccRankComparisonTallies left++sccRankComparisonEnd::sccRankComparisonTallies right
    let flags := steinerUnarySccRankComparisonReply left right
    SccRankComparisonRun (sccRankComparisonCfg (some (.compare SccRankComparisonChild.main)) suffix query [])
      (steinerUnarySccRankComparisonHalted suffix flags) (3*left+right+4) := by
  intro query flags
  let words := (List.replicate left true,List.replicate right true)
  let word := encodeSteinerBinaryComparison words
  let response := steinerBinaryComparisonOutput words
  let first := initList SccRankComparisonChild word
  let last := haltList SccRankComparisonChild response
  let extra := sccRankComparisonTapes suffix [] []
  let mount := StackIndexEmbedding.mountedReturn sccRankComparisonSlots sccRankComparisonTag .finish extra
  have native := steinerBinaryComparisonMachine_run words
  change EvalsToInTime SccRankComparisonChild.step first (some last)
    (3*(List.replicate left true).length+(List.replicate right true).length+3) at native
  simp only [List.length_replicate] at native
  have traced := StackIndexEmbedding.mountedReturn_run sccRankComparisonSlots sccRankComparisonTag .finish extra
    (base := SccRankComparisonChild.m) (host := sccRankComparisonProgram) (fun _ => rfl) native
  have wordShape : word.map steinerGraphSeedWordSymbol = query := by
    simp only [word,words,query,encodeSteinerBinaryComparison,List.map_append,List.map_cons,
      List.map_replicate,sccRankComparisonEnd]
    rfl
  have flagShape : response.map steinerGraphSeedWordSymbol = flags := sccRankComparisonReplyBits left right
  have entered : mount first =
      sccRankComparisonCfg (some (.compare SccRankComparisonChild.main)) suffix query [] := by
    apply congrArg (fun tapes : SccRankComparisonTapes =>
      (⟨some (.compare SccRankComparisonChild.main),sccRankComparisonInitial,tapes⟩ : SccRankComparisonHost.Cfg))
    apply sccRankComparisonMountedTapes
    intro i
    fin_cases i <;> first | exact wordShape | rfl
  have returned : mount last = sccRankComparisonCfg (some .finish) suffix flags [] := by
    apply congrArg (fun tapes : SccRankComparisonTapes =>
      (⟨some .finish,sccRankComparisonInitial,tapes⟩ : SccRankComparisonHost.Cfg))
    apply sccRankComparisonMountedTapes
    intro i
    fin_cases i <;> first | exact flagShape | rfl
  change SccRankComparisonRun (mount first) (mount last) (3*left+right+3) at traced
  rw [entered,returned] at traced
  have halt : SccRankComparisonRun (sccRankComparisonCfg (some .finish) suffix flags [])
      (steinerUnarySccRankComparisonHalted suffix flags) 1 := sccRankComparisonOne rfl
  have run := sccRankComparisonThen traced halt
  simpa only [Nat.add_assoc] using run

/-- Parse, compare and return two unary ranks in linear time in their framed length. -/
noncomputable def steinerUnarySccRankComparisonClock : Polynomial ℕ :=
  Polynomial.C 5*Polynomial.X

/-- The native result gives exact numeric order and equality without consuming the following word. -/
noncomputable def steinerUnarySccRankComparisonMachine_run (left right : ℕ) (suffix : SccRankComparisonWord) :
    let input := encodeSteinerUnarySccRankComparison left right suffix
    let size := (encodeSteinerUnarySccRankComparison left right []).length
    SccRankComparisonRun (initList steinerUnarySccRankComparisonMachine input)
      (steinerUnarySccRankComparisonHalted suffix (steinerUnarySccRankComparisonReply left right))
      (steinerUnarySccRankComparisonClock.eval size) := by
  intro input size
  have prepared := sccRankComparisonFrame left right suffix
  have compared := sccRankComparisonRunChild left right suffix
  have run := sccRankComparisonThen prepared compared
  have sizeEq : size = left+right+2 := by
    simp only [size,encodeSteinerUnarySccRankComparison,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccRankComparisonClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
