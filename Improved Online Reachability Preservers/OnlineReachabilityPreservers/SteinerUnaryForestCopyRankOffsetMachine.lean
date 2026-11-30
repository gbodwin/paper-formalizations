import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestAncestorAddresses
import OnlineReachabilityPreservers.SteinerScaledProductMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Compute the start of a root and direction's copied vertex block from unary coordinates. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def copyRankTallies (n : ℕ) : List Bool := List.replicate n true

/-- Supply the number of histories, the root rank, and the direction bit. -/
def encodeSteinerUnaryForestCopyRankOffset (histories root : ℕ) (side : Bool) : List Bool :=
  copyRankTallies histories++false::(copyRankTallies root++[false,side])

/-- Each root has two consecutive blocks, each with one vertex per history. -/
def steinerForestCopyRankOffsetFromDimensions (histories root : ℕ) (side : Bool) : ℕ :=
  histories*(2*root+(if side then 1 else 0))

/-- At the graph's exact history count this offset is the one used by all ancestor addresses. -/
theorem steinerForestCopyRankOffsetFromDimensions_original (n h root : ℕ) (side : Bool) :
    steinerForestCopyRankOffsetFromDimensions (heightLexBlockCount n h) root side = steinerForestCopyRankOffset n h root side := by
  unfold steinerForestCopyRankOffsetFromDimensions steinerForestCopyRankOffset
  ring

def steinerUnaryForestCopyRankOffsetAnswer (histories root : ℕ) (side : Bool) : List Bool :=
  encodeSteinerUnaryProductCount (steinerForestCopyRankOffsetFromDimensions histories root side)

private def copyRankProduct (histories root : ℕ) (side : Bool) : SteinerScaledProductRequest :=
  (histories,[(2,root),(1,if side then 1 else 0)])

private theorem copyRankProduct_value (histories root : ℕ) (side : Bool) :
    steinerScaledProduct (copyRankProduct histories root side) = steinerForestCopyRankOffsetFromDimensions histories root side := by
  simp only [copyRankProduct,steinerScaledProduct,steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.one_mul,Nat.add_zero,steinerForestCopyRankOffsetFromDimensions]
  exact Nat.mul_comm _ _

private def copyRankSide (side : Bool) : List Bool := if side then [true] else []

private theorem copyRankOperandPair (a b : ℕ) (rest : List (ℕ × ℕ)) :
    encodeSteinerUnaryProductRequests ((a,b)::rest) =
      (copyRankTallies a++false::(copyRankTallies b++[false]))++encodeSteinerUnaryProductRequests rest := by
  simp only [encodeSteinerUnaryProductRequests,List.flatMap_cons]
  rfl

private theorem copyRankProduct_word (histories root : ℕ) (side : Bool) :
    encodeSteinerScaledProductRequest (copyRankProduct histories root side) =
      copyRankTallies histories++false::([true,true,false]++copyRankTallies root++[false,true,false]++copyRankSide side++[false]) := by
  have empty : encodeSteinerUnaryProductRequests [] = [] := rfl
  cases side <;>
    simp only [copyRankProduct,encodeSteinerScaledProductRequest,copyRankOperandPair,empty,copyRankSide,
      Bool.false_eq_true,ite_false,ite_true,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] <;> rfl

private abbrev CopyRankProduct := steinerScaledProductMachine
private instance : Fintype CopyRankProduct.Λ := CopyRankProduct.ΛFin

private inductive CopyRankPhase where
  | saveHistories | saveRoot | normalizeSide | feedRoot | markFactor | feedHistories | finish
  deriving DecidableEq

private instance : Fintype CopyRankPhase where
  elems := {.saveHistories,.saveRoot,.normalizeSide,.feedRoot,.markFactor,.feedHistories,.finish}
  complete phase := by cases phase <;> decide

private abbrev CopyRankLabel := CopyRankPhase ⊕ CopyRankProduct.Λ
private abbrev CopyRankCode := StackMachineTag.Program (Fin 8) Bool CopyRankLabel (Option Bool)

private def copyRankProductTag : StackMachineTag Bool Bool CopyRankProduct.Λ CopyRankLabel (Option Bool) (Option Bool) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := Sum.inr
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copyRankProductSlots : Fin 6 ↪ Fin 8 := Fin.castLEEmb (by decide)

private def copyRankTransfer (source destination : Fin 8) (apart : source ≠ destination) (delimiter : Option Bool)
    (insert : List Bool) (phase : CopyRankPhase) (after : CopyRankLabel) :
    StackPrefixMove (Fin 8) Bool CopyRankLabel (Option Bool) where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := Sum.inl phase
  after := some after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def copyRankSaveHistories := copyRankTransfer 0 6 (by decide) (some false) [] .saveHistories (Sum.inl .saveRoot)
private def copyRankSaveRoot := copyRankTransfer 0 7 (by decide) (some false) [] .saveRoot (Sum.inl .normalizeSide)
private def copyRankFeedRoot := copyRankTransfer 7 0 (by decide) none [true,true,false] .feedRoot (Sum.inl .markFactor)
private def copyRankFeedHistories := copyRankTransfer 6 0 (by decide) none [] .feedHistories (Sum.inr CopyRankProduct.main)

private def copyRankNext (label : CopyRankLabel) : CopyRankCode := load (fun _ => none) (goto fun _ => label)
private def copyRankSidePrefix : CopyRankCode :=
  push 0 (fun _ => false) <| push 0 (fun _ => true) <| push 0 (fun _ => false) (copyRankNext (Sum.inl .feedRoot))

private def copyRankProgram : CopyRankLabel → CopyRankCode
  | Sum.inl .saveHistories => copyRankSaveHistories.code
  | Sum.inl .saveRoot => copyRankSaveRoot.code
  | Sum.inl .normalizeSide => pop 0 (fun _ => id) <| push 0 (fun _ => false) <|
      branch (·.getD false) (push 0 (fun _ => true) copyRankSidePrefix) copyRankSidePrefix
  | Sum.inl .feedRoot => copyRankFeedRoot.code
  | Sum.inl .markFactor => push 0 (fun _ => false) (copyRankNext (Sum.inl .feedHistories))
  | Sum.inl .feedHistories => copyRankFeedHistories.code
  | Sum.inl .finish => halt
  | Sum.inr label => StackIndexEmbedding.statement copyRankProductSlots
      (copyRankProductTag.returningStatement (Sum.inl .finish) (CopyRankProduct.m label))

/-- Build the two operand pairs on live unary tapes, then compute their scaled sum. -/
abbrev steinerUnaryForestCopyRankOffsetMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := CopyRankLabel
  σ := Option Bool
  m := copyRankProgram
  main := Sum.inl .saveHistories
  initialState := none

private def copyRankTapes (live out histories root : List Bool) : Fin 8 → List Bool :=
  ![live,[],[],[],out,[],histories,root]

private def copyRankCfg (label : Option CopyRankLabel) (live out histories root : List Bool) :
    steinerUnaryForestCopyRankOffsetMachine.Cfg := ⟨label,none,copyRankTapes live out histories root⟩

private abbrev CopyRankRun (a b : steinerUnaryForestCopyRankOffsetMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestCopyRankOffsetMachine.step a (some b) time

private def copyRankThen {a b c : steinerUnaryForestCopyRankOffsetMachine.Cfg} {x y : ℕ}
    (first : CopyRankRun a b x) (last : CopyRankRun b c y) :
    CopyRankRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem copyRankUpdateLive (live out histories root word : List Bool) :
    Function.update (copyRankTapes live out histories root) 0 word = copyRankTapes word out histories root := by
  funext slot; fin_cases slot <;> rfl

private theorem copyRankTallies_reverse (n : ℕ) : (copyRankTallies n).reverse = copyRankTallies n := by
  simp only [copyRankTallies,List.reverse_replicate]

private def copyRankNormalize (side : Bool) (histories root : List Bool) :
    CopyRankRun (copyRankCfg (some (Sum.inl .normalizeSide)) [side] [] histories root)
      (copyRankCfg (some (Sum.inl .feedRoot)) ([false,true,false]++copyRankSide side++[false]) [] histories root) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have read : copyRankTapes [side] [] histories root 0 = [side] := rfl
  change some (TM2.stepAux (copyRankProgram (Sum.inl .normalizeSide)) none (copyRankTapes [side] [] histories root)) = _
  simp only [copyRankProgram,copyRankSidePrefix,copyRankNext,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,copyRankUpdateLive]
  cases side <;> rfl

private def copyRankMarkFactor (live histories : List Bool) :
    CopyRankRun (copyRankCfg (some (Sum.inl .markFactor)) live [] histories [])
      (copyRankCfg (some (Sum.inl .feedHistories)) (false::live) [] histories []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (copyRankProgram (Sum.inl .markFactor)) none (copyRankTapes live [] histories [])) = _
  simp only [copyRankProgram,TM2.stepAux,copyRankNext,copyRankUpdateLive]
  rfl

private def copyRankPrepare (histories root : ℕ) (side : Bool) :
    CopyRankRun (copyRankCfg (some (Sum.inl .saveHistories)) (encodeSteinerUnaryForestCopyRankOffset histories root side) [] [] [])
      (copyRankCfg (some (Sum.inr CopyRankProduct.main)) (encodeSteinerScaledProductRequest (copyRankProduct histories root side)) [] [] [])
      (2*(histories+root+3)) := by
  let historyWord := copyRankTallies histories
  let rootWord := copyRankTallies root
  let live := rootWord++[false,side]
  let raw := historyWord++false::live
  let sidePacket := [false,true,false]++copyRankSide side++[false]
  let pairPacket := [true,true,false]++rootWord++sidePacket
  let scalePacket := historyWord++false::pairPacket
  have tally (count : ℕ) {bit : Bool} (seen : bit ∈ copyRankTallies count) : bit = true := List.eq_of_mem_replicate seen
  have saveHistory := copyRankSaveHistories.run (host := copyRankProgram) rfl historyWord (false::live)
    (copyRankTapes raw [] [] []) rfl (fun _ seen => by rw [tally histories seen]; decide) rfl
  have historyTapes : copyRankSaveHistories.afterTapes historyWord (false::live) (copyRankTapes raw [] [] []) =
      copyRankTapes live [] historyWord [] := by
    change Function.update (Function.update (copyRankTapes raw [] [] []) 6 ([]++historyWord.reverse++[])) 0 live = _
    rw [List.nil_append,List.append_nil,show historyWord.reverse = historyWord from copyRankTallies_reverse histories]
    funext slot; fin_cases slot <;> rfl
  rw [historyTapes] at saveHistory
  have historyStage : CopyRankRun (copyRankCfg (some (Sum.inl .saveHistories)) raw [] [] [])
      (copyRankCfg (some (Sum.inl .saveRoot)) live [] historyWord []) (historyWord.length+1) := saveHistory
  have saveRoot := copyRankSaveRoot.run (host := copyRankProgram) rfl rootWord [false,side]
    (copyRankTapes live [] historyWord []) rfl (fun _ seen => by rw [tally root seen]; decide) rfl
  have rootTapes : copyRankSaveRoot.afterTapes rootWord [false,side] (copyRankTapes live [] historyWord []) =
      copyRankTapes [side] [] historyWord rootWord := by
    change Function.update (Function.update (copyRankTapes live [] historyWord []) 7 ([]++rootWord.reverse++[])) 0 [side] = _
    rw [List.nil_append,List.append_nil,show rootWord.reverse = rootWord from copyRankTallies_reverse root]
    funext slot; fin_cases slot <;> rfl
  rw [rootTapes] at saveRoot
  have rootStage : CopyRankRun (copyRankCfg (some (Sum.inl .saveRoot)) live [] historyWord [])
      (copyRankCfg (some (Sum.inl .normalizeSide)) [side] [] historyWord rootWord) (rootWord.length+1) := saveRoot
  have normalized := copyRankNormalize side historyWord rootWord
  have feedRoot := copyRankFeedRoot.runAll (host := copyRankProgram) rfl rootWord (copyRankTapes sidePacket [] historyWord rootWord) rfl rfl
  have pairTapes : copyRankFeedRoot.afterTapes rootWord [] (copyRankTapes sidePacket [] historyWord rootWord) =
      copyRankTapes pairPacket [] historyWord [] := by
    change Function.update (Function.update (copyRankTapes sidePacket [] historyWord rootWord) 0
      ([true,true,false]++rootWord.reverse++sidePacket)) 7 [] = _
    rw [show rootWord.reverse = rootWord from copyRankTallies_reverse root]
    funext slot; fin_cases slot <;> rfl
  rw [pairTapes] at feedRoot
  have pairStage : CopyRankRun (copyRankCfg (some (Sum.inl .feedRoot)) sidePacket [] historyWord rootWord)
      (copyRankCfg (some (Sum.inl .markFactor)) pairPacket [] historyWord []) (rootWord.length+1) := feedRoot
  have marked := copyRankMarkFactor pairPacket historyWord
  have feedHistories := copyRankFeedHistories.runAll (host := copyRankProgram) rfl historyWord
    (copyRankTapes (false::pairPacket) [] historyWord []) rfl rfl
  have scaleTapes : copyRankFeedHistories.afterTapes historyWord [] (copyRankTapes (false::pairPacket) [] historyWord []) =
      copyRankTapes scalePacket [] [] [] := by
    change Function.update (Function.update (copyRankTapes (false::pairPacket) [] historyWord []) 0
      ([]++historyWord.reverse++false::pairPacket)) 6 [] = _
    rw [List.nil_append,show historyWord.reverse = historyWord from copyRankTallies_reverse histories]
    funext slot; fin_cases slot <;> rfl
  rw [scaleTapes] at feedHistories
  have scaleStage : CopyRankRun (copyRankCfg (some (Sum.inl .feedHistories)) (false::pairPacket) [] historyWord [])
      (copyRankCfg (some (Sum.inr CopyRankProduct.main)) scalePacket [] [] []) (historyWord.length+1) := feedHistories
  have run := copyRankThen (copyRankThen (copyRankThen (copyRankThen (copyRankThen historyStage rootStage) normalized) pairStage) marked) scaleStage
  rw [show scalePacket = encodeSteinerScaledProductRequest (copyRankProduct histories root side) from by
    rw [copyRankProduct_word]
    simp only [scalePacket,pairPacket,sidePacket,historyWord,rootWord,List.append_assoc]] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [historyWord,rootWord,copyRankTallies,List.length_replicate]
  omega

private noncomputable def copyRankRunProduct (histories root : ℕ) (side : Bool) :
    let request := copyRankProduct histories root side
    CopyRankRun (copyRankCfg (some (Sum.inr CopyRankProduct.main)) (encodeSteinerScaledProductRequest request) [] [] [])
      (copyRankCfg none [] (steinerUnaryForestCopyRankOffsetAnswer histories root side) [] []) (steinerScaledProductSteps request+1) := by
  let request := copyRankProduct histories root side
  let raw := encodeSteinerScaledProductRequest request
  let out := encodeSteinerUnaryProductCount (steinerScaledProduct request)
  let passive := copyRankTapes [] [] [] []
  let returned : CopyRankLabel := Sum.inl .finish
  have spare (slot : Fin 6) : passive (copyRankProductSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_singleton copyRankProductSlots copyRankProductTag returned passive
    spare rfl (initList CopyRankProduct raw) 0 raw (Sum.inr CopyRankProduct.main) none rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton copyRankProductSlots copyRankProductTag returned passive
    spare rfl (haltList CopyRankProduct out) 4 out returned none rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run copyRankProductSlots copyRankProductTag returned passive
    (base := CopyRankProduct.m) (host := copyRankProgram) (fun _ => rfl) (steinerScaledProductMachine_run request)
  rw [entered,left] at run
  have initial : Function.update passive (copyRankProductSlots 0) raw = copyRankTapes raw [] [] [] := by funext slot; fin_cases slot <;> rfl
  have final : Function.update passive (copyRankProductSlots 4) out = copyRankTapes [] out [] [] := by funext slot; fin_cases slot <;> rfl
  rw [initial,final] at run
  have stop : CopyRankRun (copyRankCfg (some returned) [] out [] []) (copyRankCfg none [] out [] []) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := copyRankThen run stop
  have equalOut : out = steinerUnaryForestCopyRankOffsetAnswer histories root side :=
    congrArg encodeSteinerUnaryProductCount (copyRankProduct_value histories root side)
  change CopyRankRun (copyRankCfg (some (Sum.inr CopyRankProduct.main)) raw [] [] []) (copyRankCfg none [] out [] []) _ at all
  rw [equalOut] at all
  exact all

private theorem copyRankInput_length (histories root : ℕ) (side : Bool) :
    (encodeSteinerUnaryForestCopyRankOffset histories root side).length = histories+root+3 := by
  simp only [encodeSteinerUnaryForestCopyRankOffset,copyRankTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem copyRankChild_length_le (histories root : ℕ) (side : Bool) :
    (encodeSteinerScaledProductRequest (copyRankProduct histories root side)).length ≤
      (encodeSteinerUnaryForestCopyRankOffset histories root side).length+6 := by
  rw [copyRankProduct_word,copyRankInput_length]
  have flag : (copyRankSide side).length ≤ 1 := by cases side <;> decide
  simp only [copyRankTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem copyRankPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small large order
  change p.eval small ≤ p.eval large
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem copyRankProductClock_eval (n : ℕ) :
    steinerScaledProductMachine_polytime.time.eval n = n^3+7*n^2+19*n+12 := by
  simp only [steinerScaledProductMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]

/-- The unary framing is linear and the mounted scaled product has its existing polynomial time bound. -/
noncomputable def steinerUnaryForestCopyRankOffsetClock : Polynomial ℕ :=
  steinerScaledProductMachine_polytime.time.comp (Polynomial.X+Polynomial.C 6)+Polynomial.C 2*Polynomial.X+Polynomial.C 1

/-- Compute the copied block offset in native polynomial time on the history count, root, and direction. -/
noncomputable def steinerUnaryForestCopyRankOffsetMachine_run (histories root : ℕ) (side : Bool) :
    let raw := encodeSteinerUnaryForestCopyRankOffset histories root side
    TM2OutputsInTime steinerUnaryForestCopyRankOffsetMachine raw (some (steinerUnaryForestCopyRankOffsetAnswer histories root side))
      (steinerUnaryForestCopyRankOffsetClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestCopyRankOffset histories root side
  let out := steinerUnaryForestCopyRankOffsetAnswer histories root side
  let request := copyRankProduct histories root side
  let X := raw.length
  have staged := copyRankPrepare histories root side
  have computed := copyRankRunProduct histories root side
  have run := copyRankThen staged computed
  have init : copyRankCfg (some (Sum.inl .saveHistories)) raw [] [] [] = initList steinerUnaryForestCopyRankOffsetMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (Sum.inl CopyRankPhase.saveHistories : CopyRankLabel)) none)
    funext slot; fin_cases slot <;> rfl
  have final : copyRankCfg none [] out [] [] = haltList steinerUnaryForestCopyRankOffsetMachine out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  change CopyRankRun (copyRankCfg (some (Sum.inl .saveHistories)) raw [] [] []) (copyRankCfg none [] out [] []) _ at run
  rw [init,final] at run
  have input : X = histories+root+3 := copyRankInput_length histories root side
  have child : steinerScaledProductSteps request ≤ steinerScaledProductMachine_polytime.time.eval (X+6) := by
    have bound := steinerScaledProductSteps_le request
    rw [← copyRankProductClock_eval] at bound
    exact bound.trans (copyRankPolyMono _ (copyRankChild_length_le histories root side))
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*(histories+root+3)+(steinerScaledProductSteps request+1) ≤ steinerUnaryForestCopyRankOffsetClock.eval X
  simp only [steinerUnaryForestCopyRankOffsetClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The input and output are the original unary tallies with a single direction bit in the input. -/
noncomputable def steinerUnaryForestCopyRankOffsetMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : ℕ × ℕ × Bool => encodeSteinerUnaryForestCopyRankOffset input.1 input.2.1 input.2.2)
      id (fun input => steinerUnaryForestCopyRankOffsetAnswer input.1 input.2.1 input.2.2) where
  tm := steinerUnaryForestCopyRankOffsetMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestCopyRankOffsetClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestCopyRankOffsetMachine_run input.1 input.2.1 input.2.2

theorem steinerUnaryForestCopyRankOffsetAnswer_length_le (histories root : ℕ) (side : Bool) :
    let X := (encodeSteinerUnaryForestCopyRankOffset histories root side).length
    (steinerUnaryForestCopyRankOffsetAnswer histories root side).length ≤ X*(2*X+1) := by
  let X := (encodeSteinerUnaryForestCopyRankOffset histories root side).length
  have input : X = histories+root+3 := copyRankInput_length histories root side
  have flag : (if side then 1 else 0 : ℕ) ≤ 1 := by cases side <;> decide
  change (copyRankTallies (steinerForestCopyRankOffsetFromDimensions histories root side)).length ≤ X*(2*X+1)
  simp only [copyRankTallies,List.length_replicate,steinerForestCopyRankOffsetFromDimensions]
  exact Nat.mul_le_mul (by omega) (by omega)

end OnlineReachabilityPreservers
