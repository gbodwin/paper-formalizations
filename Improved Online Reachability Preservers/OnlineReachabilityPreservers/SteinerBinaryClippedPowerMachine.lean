import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerBinaryPowerCandidateMachine

/-! Return the exact clipped power word, preserving the supplied ceiling on a tie. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The input is the exponent word and the original ceiling word. -/
def encodeSteinerBinaryClippedPower (exponent ceiling : List Bool) : List (Option Bool) :=
  encodeSteinerBinaryPowerCandidate exponent ceiling

/-- The exact metered result, including the ceiling's original padding. -/
def steinerBinaryClippedPowerAnswer (exponent ceiling : List Bool) : List (Option Bool) :=
  (binaryClippedPowerTwoWithWork exponent ceiling).1.map some

private abbrev ClippedPowerCandidate := steinerBinaryPowerCandidateMachine
private abbrev ClippedPowerCompare := steinerBinaryComparisonMachine
private instance : Fintype ClippedPowerCandidate.Λ := ClippedPowerCandidate.ΛFin
private instance : Fintype ClippedPowerCandidate.σ := ClippedPowerCandidate.σFin
private instance : Fintype ClippedPowerCompare.Λ := ClippedPowerCompare.ΛFin
private instance : Fintype ClippedPowerCompare.σ := ClippedPowerCompare.σFin

private abbrev ClippedPowerSymbol := Option Bool

private inductive ClippedPowerMove where
  | saveCeiling | feedCandidate | savePower | feedCeiling | feedPower
  | dropCompareCeiling | dropCeiling | dropPower | returnCeiling | returnPower
  deriving DecidableEq

private instance : Fintype ClippedPowerMove where
  elems := {.saveCeiling,.feedCandidate,.savePower,.feedCeiling,.feedPower,
    .dropCompareCeiling,.dropCeiling,.dropPower,.returnCeiling,.returnPower}
  complete := by intro part; cases part <;> simp

private inductive ClippedPowerLabel where
  | exponent | move (part : ClippedPowerMove) | inspectCandidate | choose
  | candidate (label : ClippedPowerCandidate.Λ) | compare (label : ClippedPowerCompare.Λ)
  deriving Fintype

private inductive ClippedPowerPort where
  | live | frame | ceiling | compareCeiling | power
  deriving DecidableEq

private def clippedPowerSlot : ClippedPowerPort → Fin 9
  | .live => 0
  | .frame => 5
  | .ceiling => 6
  | .compareCeiling => 7
  | .power => 8

private abbrev ClippedPowerRegister := Option ClippedPowerSymbol × ClippedPowerCandidate.σ × ClippedPowerCompare.σ
private abbrev ClippedPowerCode := StackMachineTag.Program (Fin 9) ClippedPowerSymbol ClippedPowerLabel ClippedPowerRegister

private def clippedPowerInitial : ClippedPowerRegister := (none,ClippedPowerCandidate.initialState,ClippedPowerCompare.initialState)
private def clippedPowerNext (label : ClippedPowerLabel) : ClippedPowerCode := load (fun _ => clippedPowerInitial) (goto fun _ => label)
private def clippedPowerStop : ClippedPowerCode := load (fun _ => clippedPowerInitial) halt
private def clippedPowerPop (port : ClippedPowerPort) (rest : ClippedPowerCode) : ClippedPowerCode :=
  pop (clippedPowerSlot port) (fun _ word => (word,ClippedPowerCandidate.initialState,ClippedPowerCompare.initialState)) rest

private def clippedPowerKeep (ports : List ClippedPowerPort) (rest : ClippedPowerCode) : ClippedPowerCode :=
  ports.foldr (fun port code => push (clippedPowerSlot port) (fun r => r.1.getD none) code) rest

private def clippedPowerCandidateStart : ClippedPowerLabel := .candidate ClippedPowerCandidate.main
private def clippedPowerCompareStart : ClippedPowerLabel := .compare ClippedPowerCompare.main

private def clippedPowerMoveFrom : ClippedPowerMove → ClippedPowerPort
  | .saveCeiling | .savePower => .live
  | .feedCandidate | .feedPower => .frame
  | .feedCeiling | .dropCompareCeiling => .compareCeiling
  | .dropCeiling | .returnCeiling => .ceiling
  | .dropPower | .returnPower => .power

private def clippedPowerMoveTo : ClippedPowerMove → List ClippedPowerPort
  | .saveCeiling => [.frame,.ceiling,.compareCeiling]
  | .savePower => [.frame,.power]
  | .feedCandidate | .feedCeiling | .feedPower | .returnCeiling | .returnPower => [.live]
  | .dropCompareCeiling | .dropCeiling | .dropPower => []

private def clippedPowerMoveNext : ClippedPowerMove → Option ClippedPowerLabel
  | .saveCeiling => some (.move .feedCandidate)
  | .feedCandidate => some clippedPowerCandidateStart
  | .savePower => some (.move .feedCeiling)
  | .feedCeiling => some (.move .feedPower)
  | .feedPower => some clippedPowerCompareStart
  | .dropCompareCeiling | .dropPower => some (.move .returnCeiling)
  | .dropCeiling => some (.move .returnPower)
  | .returnCeiling | .returnPower => none

private def clippedPowerMovePrefix : ClippedPowerMove → Option (ClippedPowerPort × ClippedPowerSymbol)
  | .feedCeiling => some (.live,none)
  | _ => none

private def clippedPowerMoveEnd (part : ClippedPowerMove) : ClippedPowerCode :=
  let next := (clippedPowerMoveNext part).elim clippedPowerStop clippedPowerNext
  (clippedPowerMovePrefix part).elim next (fun (port,symbol) => push (clippedPowerSlot port) (fun _ => symbol) next)

private def clippedPowerCandidateTag :
    StackMachineTag ClippedPowerSymbol ClippedPowerSymbol ClippedPowerCandidate.Λ ClippedPowerLabel
      ClippedPowerCandidate.σ ClippedPowerRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ClippedPowerCompare.initialState)
  readRegister r := r.2.1
  writeLabel := .candidate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def clippedPowerCompareTag :
    StackMachineTag ClippedPowerSymbol ClippedPowerSymbol ClippedPowerCompare.Λ ClippedPowerLabel
      ClippedPowerCompare.σ ClippedPowerRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ClippedPowerCandidate.initialState,r)
  readRegister r := r.2.2
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def clippedPowerSlots {k : ℕ} (upper : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def clippedPowerCandidateSlots : Fin 5 ↪ Fin 9 := clippedPowerSlots (by decide)
private def clippedPowerCompareSlots : Fin 3 ↪ Fin 9 := clippedPowerSlots (by decide)

private def clippedPowerCandidateCode : ClippedPowerLabel →
    StackMachineTag.Program (Fin 5) ClippedPowerSymbol ClippedPowerLabel ClippedPowerRegister
  | .candidate label => clippedPowerCandidateTag.returningStatement .inspectCandidate (ClippedPowerCandidate.m label)
  | _ => halt

private def clippedPowerCompareCode : ClippedPowerLabel →
    StackMachineTag.Program (Fin 3) ClippedPowerSymbol ClippedPowerLabel ClippedPowerRegister
  | .compare label => clippedPowerCompareTag.returningStatement .choose (ClippedPowerCompare.m label)
  | _ => halt

private def clippedPowerProgram : ClippedPowerLabel → ClippedPowerCode
  | .exponent => clippedPowerPop .live <| clippedPowerKeep [.frame] <|
      branch (fun r => decide (r.1 = some none)) (clippedPowerNext (.move .saveCeiling)) (clippedPowerNext .exponent)
  | .move part => clippedPowerPop (clippedPowerMoveFrom part) <|
      branch (fun r => r.1.isSome) (clippedPowerKeep (clippedPowerMoveTo part) (clippedPowerNext (.move part))) (clippedPowerMoveEnd part)
  | .inspectCandidate => clippedPowerPop .live <|
      branch (fun r => r.1.isSome) (clippedPowerNext (.move .savePower)) (clippedPowerNext (.move .dropCompareCeiling))
  | .choose => clippedPowerPop .live <|
      branch (fun r => decide (r.1 = some (some true)))
        (clippedPowerPop .live (clippedPowerNext (.move .dropCeiling)))
        (clippedPowerPop .live (clippedPowerNext (.move .dropPower)))
  | .candidate label => StackIndexEmbedding.statement clippedPowerCandidateSlots (clippedPowerCandidateCode (.candidate label))
  | .compare label => StackIndexEmbedding.statement clippedPowerCompareSlots (clippedPowerCompareCode (.compare label))

/-- The native candidate and binary comparison return exactly one of the two words. -/
abbrev steinerBinaryClippedPowerMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := ClippedPowerSymbol
  Λ := ClippedPowerLabel
  main := .exponent
  σ := ClippedPowerRegister
  initialState := clippedPowerInitial
  m := clippedPowerProgram

@[ext]
private structure ClippedPowerWords where
  live : List ClippedPowerSymbol := []
  frame : List ClippedPowerSymbol := []
  ceiling : List ClippedPowerSymbol := []
  compareCeiling : List ClippedPowerSymbol := []
  power : List ClippedPowerSymbol := []

private def clippedPowerGet (words : ClippedPowerWords) : ClippedPowerPort → List ClippedPowerSymbol
  | .live => words.live
  | .frame => words.frame
  | .ceiling => words.ceiling
  | .compareCeiling => words.compareCeiling
  | .power => words.power

private def clippedPowerPut (words : ClippedPowerWords) (port : ClippedPowerPort) (word : List ClippedPowerSymbol) : ClippedPowerWords :=
  match port with
  | .live => {words with live := word}
  | .frame => {words with frame := word}
  | .ceiling => {words with ceiling := word}
  | .compareCeiling => {words with compareCeiling := word}
  | .power => {words with power := word}

private def clippedPowerTapes (words : ClippedPowerWords) (i : Fin 9) : List ClippedPowerSymbol :=
  if i = 0 then words.live else if i = 5 then words.frame else if i = 6 then words.ceiling
  else if i = 7 then words.compareCeiling else if i = 8 then words.power else []

private def clippedPowerCfg (label : Option ClippedPowerLabel) (words : ClippedPowerWords) : steinerBinaryClippedPowerMachine.Cfg :=
  ⟨label,clippedPowerInitial,clippedPowerTapes words⟩

private abbrev ClippedPowerRun (a b : steinerBinaryClippedPowerMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryClippedPowerMachine.step a (some b) time

private def clippedPowerOne {a b : steinerBinaryClippedPowerMachine.Cfg}
    (step : steinerBinaryClippedPowerMachine.step a = some b) : ClippedPowerRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def clippedPowerThen {a b c : steinerBinaryClippedPowerMachine.Cfg} {x y : ℕ}
    (first : ClippedPowerRun a b x) (second : ClippedPowerRun b c y) : ClippedPowerRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def clippedPowerWithin {a b : steinerBinaryClippedPowerMachine.Cfg} {x y : ℕ}
    (run : ClippedPowerRun a b x) (fits : x ≤ y) : ClippedPowerRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem clippedPowerRead (words : ClippedPowerWords) (port : ClippedPowerPort) :
    clippedPowerTapes words (clippedPowerSlot port) = clippedPowerGet words port := by
  cases port <;> rfl

private theorem clippedPowerWrite (words : ClippedPowerWords) (port : ClippedPowerPort) (data : List ClippedPowerSymbol) :
    Function.update (clippedPowerTapes words) (clippedPowerSlot port) data =
      clippedPowerTapes (clippedPowerPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem clippedPowerGetPut (words : ClippedPowerWords) (port read : ClippedPowerPort) (data : List ClippedPowerSymbol) :
    clippedPowerGet (clippedPowerPut words port data) read = if read = port then data else clippedPowerGet words read := by
  cases port <;> cases read <;> rfl

private theorem clippedPowerPutPut (words : ClippedPowerWords) (port : ClippedPowerPort)
    (first second : List ClippedPowerSymbol) :
    clippedPowerPut (clippedPowerPut words port first) port second = clippedPowerPut words port second := by
  cases port <;> rfl

private theorem clippedPowerWordsEq {a b : ClippedPowerWords} (equal : ∀ port, clippedPowerGet a port = clippedPowerGet b port) :
    a = b :=
  ClippedPowerWords.ext (equal .live) (equal .frame) (equal .ceiling) (equal .compareCeiling) (equal .power)

private def clippedPowerPrepend (ports : List ClippedPowerPort) (data : List ClippedPowerSymbol)
    (words : ClippedPowerWords) : ClippedPowerWords :=
  ports.foldl (fun ws port => clippedPowerPut ws port (data++clippedPowerGet ws port)) words

private theorem clippedPowerPrependRead (ports : List ClippedPowerPort) (unique : ports.Nodup)
    (data : List ClippedPowerSymbol) (words : ClippedPowerWords) (port : ClippedPowerPort) :
    clippedPowerGet (clippedPowerPrepend ports data words) port =
      if port ∈ ports then data++clippedPowerGet words port else clippedPowerGet words port := by
  induction ports generalizing words with
  | nil => simp [clippedPowerPrepend]
  | cons headPort rest ih =>
    let next := clippedPowerPut words headPort (data++clippedPowerGet words headPort)
    have separate := List.nodup_cons.mp unique
    change clippedPowerGet (clippedPowerPrepend rest data next) port =
      if port ∈ headPort::rest then data++clippedPowerGet words port else clippedPowerGet words port
    rw [ih separate.2,clippedPowerGetPut]
    by_cases same : port = headPort
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem clippedPowerPrependEmpty (ports : List ClippedPowerPort) (unique : ports.Nodup) (words : ClippedPowerWords) :
    clippedPowerPrepend ports [] words = words := by
  apply clippedPowerWordsEq
  intro port
  simp only [clippedPowerPrependRead ports unique,List.nil_append,ite_self]

private theorem clippedPowerPrependAppend (ports : List ClippedPowerPort) (unique : ports.Nodup)
    (first second : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    clippedPowerPrepend ports first (clippedPowerPrepend ports second words) = clippedPowerPrepend ports (first++second) words := by
  apply clippedPowerWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [clippedPowerPrependRead ports unique,present,List.append_assoc]

private theorem clippedPowerPrependWrite (ports : List ClippedPowerPort) (unique : ports.Nodup)
    (part : ClippedPowerPort) (apart : part ∉ ports) (prefixWord data : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    clippedPowerPrepend ports prefixWord (clippedPowerPut words part data) =
      clippedPowerPut (clippedPowerPrepend ports prefixWord words) part data := by
  apply clippedPowerWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [clippedPowerPrependRead ports unique,clippedPowerGetPut,apart]
  · simp [clippedPowerPrependRead ports unique,clippedPowerGetPut,same]

private theorem clippedPowerKeepStepAux (ports : List ClippedPowerPort) (symbol : ClippedPowerSymbol)
    (rest : ClippedPowerCode) (words : ClippedPowerWords) :
    TM2.stepAux (clippedPowerKeep ports rest)
        (some symbol,ClippedPowerCandidate.initialState,ClippedPowerCompare.initialState)
        (clippedPowerTapes words) =
      TM2.stepAux rest
        (some symbol,ClippedPowerCandidate.initialState,ClippedPowerCompare.initialState)
        (clippedPowerTapes (clippedPowerPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (clippedPowerKeep ports rest) _ (Function.update (clippedPowerTapes words) (clippedPowerSlot port)
        (symbol::clippedPowerTapes words (clippedPowerSlot port))) = _
    rw [clippedPowerRead,clippedPowerWrite]
    exact ih _

private theorem clippedPowerMoveUnique (part : ClippedPowerMove) : (clippedPowerMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem clippedPowerMoveApart (part : ClippedPowerMove) : clippedPowerMoveFrom part ∉ clippedPowerMoveTo part := by
  cases part <;> decide +revert

private def clippedPowerFinalWords (part : ClippedPowerMove) (words : ClippedPowerWords) : ClippedPowerWords :=
  (clippedPowerMovePrefix part).elim words fun (port,symbol) => clippedPowerPut words port (symbol::clippedPowerGet words port)

private theorem clippedPowerMoveOne (part : ClippedPowerMove) (symbol : ClippedPowerSymbol) (tail : List ClippedPowerSymbol)
    (words : ClippedPowerWords) :
    steinerBinaryClippedPowerMachine.step
      (clippedPowerCfg (some (.move part)) (clippedPowerPut words (clippedPowerMoveFrom part) (symbol::tail))) =
      some (clippedPowerCfg (some (.move part))
        (clippedPowerPut (clippedPowerPrepend (clippedPowerMoveTo part) [symbol] words) (clippedPowerMoveFrom part) tail)) := by
  change some (TM2.stepAux (clippedPowerProgram (.move part)) clippedPowerInitial
    (clippedPowerTapes (clippedPowerPut words (clippedPowerMoveFrom part) (symbol::tail)))) = _
  simp only [clippedPowerProgram,clippedPowerPop,TM2.stepAux,clippedPowerRead,clippedPowerGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,clippedPowerWrite,clippedPowerPutPut]
  rw [clippedPowerKeepStepAux,clippedPowerPrependWrite _ (clippedPowerMoveUnique part) _ (clippedPowerMoveApart part)]
  rfl

private theorem clippedPowerMoveLast (part : ClippedPowerMove) (words : ClippedPowerWords) :
    steinerBinaryClippedPowerMachine.step
      (clippedPowerCfg (some (.move part)) (clippedPowerPut words (clippedPowerMoveFrom part) [])) =
      some (clippedPowerCfg (clippedPowerMoveNext part) (clippedPowerFinalWords part (clippedPowerPut words (clippedPowerMoveFrom part) []))) := by
  change some (TM2.stepAux (clippedPowerProgram (.move part)) clippedPowerInitial
    (clippedPowerTapes (clippedPowerPut words (clippedPowerMoveFrom part) []))) = _
  simp only [clippedPowerProgram,clippedPowerPop,TM2.stepAux,clippedPowerRead,clippedPowerGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,clippedPowerWrite,clippedPowerPutPut]
  unfold clippedPowerMoveEnd clippedPowerFinalWords
  cases chosen : clippedPowerMovePrefix part with
  | none => cases clippedPowerMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((clippedPowerMoveNext part).elim clippedPowerStop clippedPowerNext) clippedPowerInitial
      (Function.update _ _ _)) = _
    rw [clippedPowerWrite]
    simp only [clippedPowerRead]
    cases clippedPowerMoveNext part <;> rfl

private def clippedPowerMove (part : ClippedPowerMove) (word : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    ClippedPowerRun (clippedPowerCfg (some (.move part)) (clippedPowerPut words (clippedPowerMoveFrom part) word))
      (clippedPowerCfg (clippedPowerMoveNext part) (clippedPowerFinalWords part (clippedPowerPut
        (clippedPowerPrepend (clippedPowerMoveTo part) word.reverse words) (clippedPowerMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,clippedPowerPrependEmpty _ (clippedPowerMoveUnique part)]
    exact clippedPowerOne (clippedPowerMoveLast part words)
  | cons symbol word ih =>
    have first := clippedPowerOne (clippedPowerMoveOne part symbol word words)
    have all := clippedPowerThen first (ih (clippedPowerPrepend (clippedPowerMoveTo part) [symbol] words))
    rw [clippedPowerPrependAppend _ (clippedPowerMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem clippedPowerInit (word : List ClippedPowerSymbol) :
    initList steinerBinaryClippedPowerMachine word = clippedPowerCfg (some .exponent) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List ClippedPowerSymbol =>
    (⟨some .exponent,clippedPowerInitial,stk⟩ : steinerBinaryClippedPowerMachine.Cfg))
  funext i
  simp [steinerBinaryClippedPowerMachine,clippedPowerTapes]

private theorem clippedPowerHalt (word : List ClippedPowerSymbol) :
    haltList steinerBinaryClippedPowerMachine word = clippedPowerCfg none {live := word} := by
  apply congrArg (fun stk : Fin 9 → List ClippedPowerSymbol =>
    (⟨none,clippedPowerInitial,stk⟩ : steinerBinaryClippedPowerMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerBinaryClippedPowerMachine,clippedPowerTapes,out]

private theorem clippedPowerExponentStep (symbol : ClippedPowerSymbol) (rest : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    steinerBinaryClippedPowerMachine.step (clippedPowerCfg (some .exponent) {words with live := symbol::rest}) =
      some (clippedPowerCfg (some (if symbol.isNone then .move .saveCeiling else .exponent))
        {words with live := rest,frame := symbol::words.frame}) := by
  cases symbol <;>
    change some (⟨some _,clippedPowerInitial,Function.update (Function.update
      (clippedPowerTapes {words with live := _::rest}) (clippedPowerSlot .live) rest)
      (clippedPowerSlot .frame) _⟩ : steinerBinaryClippedPowerMachine.Cfg) = _ <;>
    rw [clippedPowerWrite,clippedPowerWrite] <;> rfl

private def clippedPowerReadExponent (bits : List Bool) (rest : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    ClippedPowerRun (clippedPowerCfg (some .exponent) {words with live := bits.map some++none::rest})
      (clippedPowerCfg (some (.move .saveCeiling))
        {words with live := rest,frame := none::((bits.map some).reverse++words.frame)}) (bits.length+1) := by
  induction bits generalizing words with
  | nil => exact clippedPowerOne (clippedPowerExponentStep none rest words)
  | cons bit bits ih =>
    have step := clippedPowerOne (clippedPowerExponentStep (some bit) (bits.map some++none::rest) words)
    have tail := ih {words with frame := some bit::words.frame}
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Option.isNone_some,Bool.false_eq_true,ite_false,List.length_cons,Nat.add_comm] using clippedPowerThen step tail

private def clippedPowerPrepare (bits : List Bool) (ceiling : List ClippedPowerSymbol) :
    let input := bits.map some++none::ceiling
    ClippedPowerRun (initList steinerBinaryClippedPowerMachine input)
      (clippedPowerCfg (some clippedPowerCandidateStart) {live := input,ceiling := ceiling.reverse,compareCeiling := ceiling.reverse})
      (2*input.length+2) := by
  let E := bits.map some
  let W := E++none::ceiling
  have read := clippedPowerReadExponent bits ceiling {}
  have save := clippedPowerMove .saveCeiling ceiling {frame := none::E.reverse}
  have feed := clippedPowerMove .feedCandidate (ceiling.reverse++none::E.reverse)
    {ceiling := ceiling.reverse,compareCeiling := ceiling.reverse}
  simp only [List.append_nil] at read
  simp only [clippedPowerMoveFrom,clippedPowerMoveTo,clippedPowerMoveNext,clippedPowerMovePrefix,clippedPowerFinalWords,
    Option.elim_none,clippedPowerPut,clippedPowerGet,clippedPowerPrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append] at save feed
  have all := clippedPowerThen (clippedPowerThen read save) feed
  change ClippedPowerRun (initList steinerBinaryClippedPowerMachine W)
    (clippedPowerCfg (some clippedPowerCandidateStart) {live := W,ceiling := ceiling.reverse,compareCeiling := ceiling.reverse}) (2*W.length+2)
  rw [clippedPowerInit]
  apply clippedPowerWithin all
  simp only [W,E,List.length_append,List.length_cons,List.length_map,List.length_reverse]
  omega

private theorem clippedPowerInspect (word : List ClippedPowerSymbol) (words : ClippedPowerWords) :
    steinerBinaryClippedPowerMachine.step (clippedPowerCfg (some .inspectCandidate) {words with live := word}) =
      some (clippedPowerCfg (some (if word.isEmpty then .move .dropCompareCeiling else .move .savePower))
        {words with live := word.tail}) := by
  cases word <;>
    change some (⟨some (.move _),clippedPowerInitial,Function.update (clippedPowerTapes {words with live := _})
      (clippedPowerSlot .live) _⟩ : steinerBinaryClippedPowerMachine.Cfg) = _ <;>
    rw [clippedPowerWrite] <;> rfl

private def clippedPowerPrepareComparison (word ceiling : List ClippedPowerSymbol) :
    ClippedPowerRun (clippedPowerCfg (some (.move .savePower)) {live := word,ceiling := ceiling.reverse,compareCeiling := ceiling.reverse})
      (clippedPowerCfg (some clippedPowerCompareStart) {live := word++none::ceiling,ceiling := ceiling.reverse,power := word.reverse})
      (2*word.length+ceiling.length+3) := by
  have save := clippedPowerMove .savePower word {ceiling := ceiling.reverse,compareCeiling := ceiling.reverse}
  have feedCeiling := clippedPowerMove .feedCeiling ceiling.reverse {ceiling := ceiling.reverse,power := word.reverse,frame := word.reverse}
  have feedPower := clippedPowerMove .feedPower word.reverse {live := none::ceiling,ceiling := ceiling.reverse,power := word.reverse}
  simp only [clippedPowerMoveFrom,clippedPowerMoveTo,clippedPowerMoveNext,clippedPowerMovePrefix,clippedPowerFinalWords,
    Option.elim_none,Option.elim_some,clippedPowerPut,clippedPowerGet,clippedPowerPrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse] at save feedCeiling feedPower
  apply clippedPowerWithin (clippedPowerThen (clippedPowerThen save feedCeiling) feedPower)
  omega

private theorem clippedPowerChoose (less equal : Bool) (words : ClippedPowerWords) :
    steinerBinaryClippedPowerMachine.step (clippedPowerCfg (some .choose) {words with live := [some less,some equal]}) =
      some (clippedPowerCfg (some (if less then .move .dropCeiling else .move .dropPower)) {words with live := []}) := by
  cases less <;>
    change some (⟨some (.move _),clippedPowerInitial,Function.update (Function.update
      (clippedPowerTapes {words with live := [some _,some equal]}) (clippedPowerSlot .live) [some equal])
      (clippedPowerSlot .live) []⟩ : steinerBinaryClippedPowerMachine.Cfg) = _ <;>
    rw [clippedPowerWrite,clippedPowerWrite] <;> rfl

private def clippedPowerMissing (ceiling : List ClippedPowerSymbol) :
    ClippedPowerRun (clippedPowerCfg (some (.move .dropCompareCeiling)) {ceiling := ceiling.reverse,compareCeiling := ceiling.reverse})
      (haltList steinerBinaryClippedPowerMachine ceiling) (2*ceiling.length+2) := by
  have drop := clippedPowerMove .dropCompareCeiling ceiling.reverse {ceiling := ceiling.reverse}
  have write := clippedPowerMove .returnCeiling ceiling.reverse {}
  simp only [clippedPowerMoveFrom,clippedPowerMoveTo,clippedPowerMoveNext,clippedPowerMovePrefix,clippedPowerFinalWords,
    Option.elim_none,clippedPowerPut,clippedPowerGet,clippedPowerPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse] at drop write
  rw [clippedPowerHalt]
  apply clippedPowerWithin (clippedPowerThen drop write)
  omega

private def clippedPowerReturn (less : Bool) (word ceiling : List ClippedPowerSymbol) :
    ClippedPowerRun (clippedPowerCfg (some (if less then .move .dropCeiling else .move .dropPower))
      {ceiling := ceiling.reverse,power := word.reverse})
      (haltList steinerBinaryClippedPowerMachine (if less then word else ceiling)) (word.length+ceiling.length+2) := by
  rw [clippedPowerHalt]
  cases less with
  | false =>
    have drop := clippedPowerMove .dropPower word.reverse {ceiling := ceiling.reverse}
    have write := clippedPowerMove .returnCeiling ceiling.reverse {}
    simp only [clippedPowerMoveFrom,clippedPowerMoveTo,clippedPowerMoveNext,clippedPowerMovePrefix,clippedPowerFinalWords,
      Option.elim_none,clippedPowerPut,clippedPowerGet,clippedPowerPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
      List.reverse_reverse,List.length_reverse] at drop write
    apply clippedPowerWithin (clippedPowerThen drop write)
    omega
  | true =>
    have drop := clippedPowerMove .dropCeiling ceiling.reverse {power := word.reverse}
    have write := clippedPowerMove .returnPower word.reverse {}
    simp only [clippedPowerMoveFrom,clippedPowerMoveTo,clippedPowerMoveNext,clippedPowerMovePrefix,clippedPowerFinalWords,
      Option.elim_none,clippedPowerPut,clippedPowerGet,clippedPowerPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
      List.reverse_reverse,List.length_reverse] at drop write
    apply clippedPowerWithin (clippedPowerThen drop write)
    omega

private theorem clippedPowerExtraBelow (words : ClippedPowerWords) (i : Fin 9) (below : i.val < 5) :
    clippedPowerTapes {words with live := []} i = [] := by
  have apart (j : Fin 9) (above : 5 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [clippedPowerTapes,apart 5 (by decide),apart 6 (by decide),apart 7 (by decide),apart 8 (by decide),ite_false,ite_self]

private noncomputable def clippedPowerMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag ClippedPowerSymbol ClippedPowerSymbol L ClippedPowerLabel R ClippedPowerRegister)
    (returnTo : ClippedPowerLabel) (words : ClippedPowerWords) (c : Turing.TM2.Cfg (fun _ : Fin k => ClippedPowerSymbol) L R) :
    steinerBinaryClippedPowerMachine.Cfg :=
  StackIndexEmbedding.configuration slot (clippedPowerTapes {words with live := []}) (tag.returningConfiguration returnTo c)

private noncomputable def clippedPowerMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag ClippedPowerSymbol ClippedPowerSymbol L ClippedPowerLabel R ClippedPowerRegister)
    (returnTo : ClippedPowerLabel) (words : ClippedPowerWords)
    (base : L → StackMachineTag.Program (Fin k) ClippedPowerSymbol L R)
    (code : ClippedPowerLabel → StackMachineTag.Program (Fin k) ClippedPowerSymbol ClippedPowerLabel ClippedPowerRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, clippedPowerProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => ClippedPowerSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ClippedPowerRun (clippedPowerMounted slot tag returnTo words a) (clippedPowerMounted slot tag returnTo words b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => ClippedPowerSymbol) L R} (step : TM2.step base c = some d) :
      steinerBinaryClippedPowerMachine.step (clippedPowerMounted slot tag returnTo words c) =
        some (clippedPowerMounted slot tag returnTo words d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (clippedPowerTapes {words with live := []})
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (clippedPowerMounted slot tag returnTo words) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem clippedPowerMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 5)
    (port : Fin k) (word : List ClippedPowerSymbol) (words : ClippedPowerWords) (active : Fin k → List ClippedPowerSymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (clippedPowerTapes {words with live := []}) =
      Function.update (clippedPowerTapes {words with live := []}) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,clippedPowerExtraBelow _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem clippedPowerBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 5)
    (tag : StackMachineTag ClippedPowerSymbol ClippedPowerSymbol L ClippedPowerLabel R ClippedPowerRegister) (returnTo label : ClippedPowerLabel)
    (words : ClippedPowerWords) (port : Fin k) (live : slot port = clippedPowerSlot .live) (word : List ClippedPowerSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => ClippedPowerSymbol) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = clippedPowerInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else []) :
    clippedPowerMounted slot tag returnTo words c = clippedPowerCfg (some label) {words with live := word} := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (clippedPowerTapes {words with live := []})⟩ :
    steinerBinaryClippedPowerMachine.Cfg) = _
  rw [labelEq,registerEq,clippedPowerMountedTapes slot below port word words _ tapesEq,live,clippedPowerWrite]
  rfl

private noncomputable def clippedPowerCandidateRun (ceiling : List ClippedPowerSymbol)
    {input output : List ClippedPowerSymbol} {time : ℕ} (run : TM2OutputsInTime ClippedPowerCandidate input (some output) time) :
    ClippedPowerRun (clippedPowerCfg (some clippedPowerCandidateStart) {live := input,ceiling := ceiling,compareCeiling := ceiling})
      (clippedPowerCfg (some .inspectCandidate) {live := output,ceiling := ceiling,compareCeiling := ceiling}) time := by
  let saved : ClippedPowerWords := {ceiling := ceiling,compareCeiling := ceiling}
  have below (i : Fin 5) : (clippedPowerCandidateSlots i).val < 5 := i.isLt
  have first := clippedPowerBoundary clippedPowerCandidateSlots below clippedPowerCandidateTag .inspectCandidate clippedPowerCandidateStart
    saved 0 rfl input (initList ClippedPowerCandidate input) rfl rfl (by
      intro i
      change ((initList ClippedPowerCandidate input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have last := clippedPowerBoundary clippedPowerCandidateSlots below clippedPowerCandidateTag .inspectCandidate .inspectCandidate
    saved 0 rfl output (haltList ClippedPowerCandidate output) rfl rfl (by
      intro i
      change ((haltList ClippedPowerCandidate output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := clippedPowerMountRun clippedPowerCandidateSlots clippedPowerCandidateTag .inspectCandidate saved ClippedPowerCandidate.m
    clippedPowerCandidateCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def clippedPowerComparisonRun (ceiling power : List ClippedPowerSymbol)
    {input output : List ClippedPowerSymbol} {time : ℕ} (run : TM2OutputsInTime ClippedPowerCompare input (some output) time) :
    ClippedPowerRun (clippedPowerCfg (some clippedPowerCompareStart) {live := input,ceiling := ceiling,power := power})
      (clippedPowerCfg (some .choose) {live := output,ceiling := ceiling,power := power}) time := by
  let saved : ClippedPowerWords := {ceiling := ceiling,power := power}
  have below (i : Fin 3) : (clippedPowerCompareSlots i).val < 5 := i.isLt.trans_le (by decide)
  have first := clippedPowerBoundary clippedPowerCompareSlots below clippedPowerCompareTag .choose clippedPowerCompareStart
    saved 0 rfl input (initList ClippedPowerCompare input) rfl rfl (by
      intro i
      change ((initList ClippedPowerCompare input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have last := clippedPowerBoundary clippedPowerCompareSlots below clippedPowerCompareTag .choose .choose
    saved 0 rfl output (haltList ClippedPowerCompare output) rfl rfl (by
      intro i
      change ((haltList ClippedPowerCompare output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := clippedPowerMountRun clippedPowerCompareSlots clippedPowerCompareTag .choose saved ClippedPowerCompare.m
    clippedPowerCompareCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem clippedPowerCandidateAnswer (exponent ceiling : List Bool) :
    steinerBinaryPowerCandidateAnswer exponent ceiling =
      match steinerBinaryPowerTwoCandidate (binaryWordValue exponent) ceiling.length with
      | none => []
      | some word => none::word.map some := by
  unfold steinerBinaryPowerCandidateAnswer
  cases steinerBinaryPowerTwoCandidate (binaryWordValue exponent) ceiling.length <;> rfl

private theorem clippedPowerCandidateLength {exponent ceiling word : List Bool}
    (found : steinerBinaryPowerTwoCandidate (binaryWordValue exponent) ceiling.length = some word) : word.length ≤ ceiling.length := by
  unfold steinerBinaryPowerTwoCandidate at found
  split at found
  · cases Option.some.inj found
    simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega
  · contradiction

/-- Copying the ceiling and comparing a possible candidate adds a linear
charge to the native bounded-exponent run. -/
def steinerBinaryClippedPowerTime (size : ℕ) : ℕ := steinerBinaryPowerCandidateTime size+11*size+12

/-- From two raw binary words, return exactly the bit-metered clipped power. -/
noncomputable def steinerBinaryClippedPowerMachine_run (exponent ceiling : List Bool) :
    let input := encodeSteinerBinaryClippedPower exponent ceiling
    TM2OutputsInTime steinerBinaryClippedPowerMachine input (some (steinerBinaryClippedPowerAnswer exponent ceiling))
      (steinerBinaryClippedPowerTime input.length) := by
  let I := encodeSteinerBinaryClippedPower exponent ceiling
  let X := I.length
  let C := ceiling.map some
  have size : X = exponent.length+ceiling.length+1 := by
    change (exponent.map some++none::ceiling.map some).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have ceilingFits : ceiling.length ≤ X := by omega
  have prepare : ClippedPowerRun (initList steinerBinaryClippedPowerMachine I)
      (clippedPowerCfg (some clippedPowerCandidateStart) {live := I,ceiling := C.reverse,compareCeiling := C.reverse}) (2*X+2) :=
    clippedPowerPrepare exponent C
  have candidate := steinerBinaryPowerCandidateMachine_run exponent ceiling
  change TM2OutputsInTime ClippedPowerCandidate I (some (steinerBinaryPowerCandidateAnswer exponent ceiling))
    (steinerBinaryPowerCandidateTime X) at candidate
  rw [clippedPowerCandidateAnswer] at candidate
  change TM2OutputsInTime steinerBinaryClippedPowerMachine I (some (steinerBinaryClippedPowerAnswer exponent ceiling))
    (steinerBinaryClippedPowerTime X)
  cases found : steinerBinaryPowerTwoCandidate (binaryWordValue exponent) ceiling.length with
  | none =>
    rw [found] at candidate
    have search := clippedPowerCandidateRun C.reverse candidate
    have inspect := clippedPowerOne (clippedPowerInspect [] {ceiling := C.reverse,compareCeiling := C.reverse})
    have all := clippedPowerThen (clippedPowerThen (clippedPowerThen prepare search) inspect) (clippedPowerMissing C)
    have output : steinerBinaryClippedPowerAnswer exponent ceiling = C := by
      rw [steinerBinaryClippedPowerAnswer,binaryClippedPowerTwoWithWork_eq_candidate,found]
    rw [output]
    apply clippedPowerWithin all
    change 2*X+2+steinerBinaryPowerCandidateTime X+1+(2*C.length+2) ≤ steinerBinaryPowerCandidateTime X+11*X+12
    simp only [C,List.length_map]
    omega
  | some word =>
    let W := word.map some
    let less := decide (binaryWordValue word < binaryWordValue ceiling)
    let equal := (binaryEqualWithWork word ceiling).1
    have wordFits := (clippedPowerCandidateLength found).trans ceilingFits
    rw [found] at candidate
    have search := clippedPowerCandidateRun C.reverse candidate
    have inspect := clippedPowerOne (clippedPowerInspect (none::W) {ceiling := C.reverse,compareCeiling := C.reverse})
    have feed := clippedPowerPrepareComparison W C
    have compare := steinerBinaryComparisonMachine_run (word,ceiling)
    change TM2OutputsInTime ClippedPowerCompare (W++none::C)
      (some [some (binaryLessWithWork word ceiling false).1,some equal]) (3*word.length+ceiling.length+3) at compare
    have decision := (binaryLessWithWork_noBorrow_spec word ceiling).1
    change (binaryLessWithWork word ceiling false).1 = less at decision
    rw [decision] at compare
    have run := clippedPowerComparisonRun C.reverse W.reverse compare
    have choose := clippedPowerOne (clippedPowerChoose less equal {ceiling := C.reverse,power := W.reverse})
    have start := clippedPowerThen (clippedPowerThen (clippedPowerThen prepare search) inspect) feed
    have all := clippedPowerThen (clippedPowerThen (clippedPowerThen start run) choose) (clippedPowerReturn less W C)
    have output : steinerBinaryClippedPowerAnswer exponent ceiling = if less then W else C := by
      rw [steinerBinaryClippedPowerAnswer,binaryClippedPowerTwoWithWork_eq_candidate,found]
      by_cases below : binaryWordValue word < binaryWordValue ceiling <;>
        simp only [less,below,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,W,C]
    rw [output]
    apply clippedPowerWithin all
    change 2*X+2+steinerBinaryPowerCandidateTime X+1+(2*W.length+C.length+3)+(3*word.length+ceiling.length+3)+1+
      (W.length+C.length+2) ≤ steinerBinaryPowerCandidateTime X+11*X+12
    simp only [W,C,List.length_map]
    omega

/-- One transition polynomial for every supplied exponent and ceiling word. -/
noncomputable def steinerBinaryClippedPowerMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List Bool × List Bool => encodeSteinerBinaryClippedPower input.1 input.2)
      id (fun input => steinerBinaryClippedPowerAnswer input.1 input.2) where
  tm := steinerBinaryClippedPowerMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerBinaryPowerCandidateMachine_polytime.time+Polynomial.C 11*Polynomial.X+Polynomial.C 12
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerBinaryPowerCandidateMachine_polytime,steinerBinaryPowerCandidateTime,steinerBinaryClippedPowerTime] using
      steinerBinaryClippedPowerMachine_run input.1 input.2

end OnlineReachabilityPreservers
