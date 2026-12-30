import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestSeedPositionBatch
import OnlineReachabilityPreservers.SteinerScaledProductMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Compute the mixed-radix base of a trial, root, and tier on supplied unary dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- `histories` is the number of copied history nodes on one side of a root. -/
structure SteinerForestSeedBaseInput where
  vertices : ℕ
  histories : ℕ
  width : ℕ
  trial : ℕ
  root : ℕ
  tier : ℕ
  deriving DecidableEq

abbrev SteinerForestSeedBaseSymbol := Unit ⊕ Bool
private abbrev SeedBaseSymbol := SteinerForestSeedBaseSymbol
private abbrev SeedBaseProduct := steinerUnaryProductMachine
private abbrev SeedBaseScale := steinerScaledProductMachine

private def seedBaseTally : SeedBaseSymbol := Sum.inr true
private def seedBaseField : SeedBaseSymbol := Sum.inr false
private def seedBaseDivider : SeedBaseSymbol := Sum.inl ()
private def seedBaseTallies (n : ℕ) : List SeedBaseSymbol := List.replicate n seedBaseTally

private def seedBaseTrialPairs (input : SteinerForestSeedBaseInput) : List (ℕ × ℕ) :=
  [(input.trial,input.vertices),(input.root,1)]

private def seedBaseTrial (input : SteinerForestSeedBaseInput) : List SeedBaseSymbol :=
  (encodeSteinerUnaryProductRequests (seedBaseTrialPairs input)).map Sum.inr

private def seedBaseWidth (input : SteinerForestSeedBaseInput) : List SeedBaseSymbol :=
  seedBaseTallies input.width++[seedBaseField]

private def seedBaseTail (input : SteinerForestSeedBaseInput) : List SeedBaseSymbol :=
  seedBaseField::(encodeSteinerUnaryProductRequests [(1,input.tier)]).map Sum.inr

/-- The trial/root subtotal operands, history count, width, and tier are framed separately. -/
def encodeSteinerUnaryForestSeedBase (input : SteinerForestSeedBaseInput) : List SteinerForestSeedBaseSymbol :=
  seedBaseTrial input++seedBaseDivider::(seedBaseTallies input.histories++seedBaseDivider::
    (seedBaseWidth input++seedBaseDivider::seedBaseTail input))

/-- The root position in the early field is the start of the corresponding tier block. -/
def steinerForestSeedBaseValue (input : SteinerForestSeedBaseInput) : ℕ :=
  (((input.trial*input.vertices+input.root)*input.width)+input.tier)*(2*input.histories+1)

def steinerUnaryForestSeedBaseAnswer (input : SteinerForestSeedBaseInput) : List SteinerForestSeedBaseSymbol :=
  seedBaseTallies (steinerForestSeedBaseValue input)

/-- At the original number of histories, the arithmetic base is the actual early seed position. -/
theorem steinerForestSeedBaseValue_original {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1)) :
    steinerForestSeedBaseValue ⟨n,heightLexBlockCount n h,(forestScale G h).log2+1,trial.val,root.val,tier.val⟩ =
      (finSteinerEarlyCoordinateIndexWithWordWork G h ((forestScale G h).log2+1) rfl (trial,root,tier,none)).val :=
  steinerForestTierSeedBase_eq G h trial root tier

private def seedBaseScaledRequest (input : SteinerForestSeedBaseInput) : SteinerScaledProductRequest :=
  (2*input.histories+1,[(input.width,steinerUnaryProductSum (seedBaseTrialPairs input)),(1,input.tier)])

private theorem seedBaseScaledValue (input : SteinerForestSeedBaseInput) :
    steinerScaledProduct (seedBaseScaledRequest input) = steinerForestSeedBaseValue input := by
  simp only [seedBaseScaledRequest,steinerScaledProduct,steinerUnaryProductSum,seedBaseTrialPairs,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.mul_one,Nat.one_mul,Nat.add_zero,steinerForestSeedBaseValue]
  ring

private instance : Fintype SeedBaseProduct.Λ := SeedBaseProduct.ΛFin
private instance : Fintype SeedBaseProduct.σ := SeedBaseProduct.σFin
private instance : Fintype SeedBaseScale.Λ := SeedBaseScale.ΛFin
private instance : Fintype SeedBaseScale.σ := SeedBaseScale.σFin

private inductive SeedBaseMove where
  | saveTrial | feedTrial | saveWidth | feedSubtotal | feedHead
  deriving DecidableEq

private instance : Fintype SeedBaseMove where
  elems := {.saveTrial,.feedTrial,.saveWidth,.feedSubtotal,.feedHead}
  complete move := by cases move <;> decide

private inductive SeedBaseLabel where
  | move (phase : SeedBaseMove)
  | subtotal (label : SeedBaseProduct.Λ)
  | double
  | scale (label : SeedBaseScale.Λ)
  | finish
  deriving Fintype

private abbrev SeedBaseRegister := Option SeedBaseSymbol × SeedBaseProduct.σ × SeedBaseScale.σ
private abbrev SeedBaseCode := StackMachineTag.Program (Fin 8) SeedBaseSymbol SeedBaseLabel SeedBaseRegister

private def seedBaseRegister (seen : Option SeedBaseSymbol) : SeedBaseRegister :=
  (seen,SeedBaseProduct.initialState,SeedBaseScale.initialState)
private def seedBaseInitial := seedBaseRegister none
private def seedBaseSubtotalLabel : SeedBaseLabel := .subtotal SeedBaseProduct.main
private def seedBaseScaleLabel : SeedBaseLabel := .scale SeedBaseScale.main

private def seedBaseProductSlots : Fin 5 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def seedBaseScaleSlots : Fin 6 ↪ Fin 8 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 8) 7).toEmbedding

private def seedBaseProductTag : StackMachineTag Bool SeedBaseSymbol SeedBaseProduct.Λ SeedBaseLabel
    SeedBaseProduct.σ SeedBaseRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,r,SeedBaseScale.initialState)
  readRegister r := r.2.1
  writeLabel := .subtotal
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedBaseScaleTag : StackMachineTag Bool SeedBaseSymbol SeedBaseScale.Λ SeedBaseLabel
    SeedBaseScale.σ SeedBaseRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,SeedBaseProduct.initialState,r)
  readRegister r := r.2.2
  writeLabel := .scale
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedBaseTransfer (source destination : Fin 8) (apart : source ≠ destination)
    (delimiter : Option SeedBaseSymbol) (phase : SeedBaseMove) (after : SeedBaseLabel) :
    StackPrefixMove (Fin 8) SeedBaseSymbol SeedBaseLabel SeedBaseRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move phase
  after := some after
  initial := seedBaseInitial
  record := seedBaseRegister
  read := Prod.fst
  read_record _ := rfl

private def seedBaseMove : SeedBaseMove → StackPrefixMove (Fin 8) SeedBaseSymbol SeedBaseLabel SeedBaseRegister
  | .saveTrial => seedBaseTransfer 7 6 (by decide) (some seedBaseDivider) .saveTrial (.move .feedTrial)
  | .feedTrial => seedBaseTransfer 6 0 (by decide) none .feedTrial seedBaseSubtotalLabel
  | .saveWidth => seedBaseTransfer 7 6 (by decide) (some seedBaseDivider) .saveWidth (.move .feedSubtotal)
  | .feedSubtotal => seedBaseTransfer 4 7 (by decide) none .feedSubtotal (.move .feedHead)
  | .feedHead => seedBaseTransfer 6 7 (by decide) none .feedHead seedBaseScaleLabel

private def seedBaseNext (label : SeedBaseLabel) : SeedBaseCode :=
  load (fun _ => seedBaseInitial) (goto fun _ => label)

private def seedBaseProgram : SeedBaseLabel → SeedBaseCode
  | .move phase => (seedBaseMove phase).code
  | .subtotal label => StackIndexEmbedding.statement seedBaseProductSlots
      (seedBaseProductTag.returningStatement .double (SeedBaseProduct.m label))
  | .double => pop 7 (fun _ => seedBaseRegister) <|
      branch (fun r => decide (r.1 = some seedBaseTally))
        (push 6 (fun _ => seedBaseTally) <| push 6 (fun _ => seedBaseTally) (seedBaseNext .double))
        (push 6 (fun _ => seedBaseTally) <| push 6 (fun _ => seedBaseField) (seedBaseNext (.move .saveWidth)))
  | .scale label => StackIndexEmbedding.statement seedBaseScaleSlots
      (seedBaseScaleTag.returningStatement .finish (SeedBaseScale.m label))
  | .finish => halt

/-- Evaluate the original seed block base using two mounted native arithmetic programs. -/
abbrev steinerUnaryForestSeedBaseMachine : FinTM2 where
  K := Fin 8
  k₀ := 7
  k₁ := 4
  Γ _ := SeedBaseSymbol
  Λ := SeedBaseLabel
  σ := SeedBaseRegister
  m := seedBaseProgram
  main := .move .saveTrial
  initialState := seedBaseInitial

private def seedBaseTapes (first out scratch live : List SeedBaseSymbol) : Fin 8 → List SeedBaseSymbol :=
  ![first,[],[],[],out,[],scratch,live]

private def seedBaseCfg (label : Option SeedBaseLabel) (first out scratch live : List SeedBaseSymbol) :
    steinerUnaryForestSeedBaseMachine.Cfg := ⟨label,seedBaseInitial,seedBaseTapes first out scratch live⟩

private abbrev SeedBaseRun (a b : steinerUnaryForestSeedBaseMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestSeedBaseMachine.step a (some b) time

private def seedBaseThen {a b c : steinerUnaryForestSeedBaseMachine.Cfg} {x y : ℕ}
    (first : SeedBaseRun a b x) (last : SeedBaseRun b c y) : SeedBaseRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem seedBaseClean (word : List Bool) : seedBaseDivider ∉ word.map Sum.inr := by
  intro present
  obtain ⟨bit,_,same⟩ := List.mem_map.mp present
  cases same

private theorem seedBaseTalliesMap (n : ℕ) : (encodeSteinerUnaryProductCount n).map Sum.inr = seedBaseTallies n := by
  simp only [encodeSteinerUnaryProductCount,List.map_replicate,seedBaseTallies,seedBaseTally]

private def seedBaseTransferRun (phase : SeedBaseMove) (word boundary : List SeedBaseSymbol)
    (before after : Fin 8 → List SeedBaseSymbol) (input : before (seedBaseMove phase).source = word++boundary)
    (allowed : ∀ letter ∈ word, (seedBaseMove phase).accept (some letter) = true)
    (stop : (seedBaseMove phase).accept boundary.head? = false)
    (shape : (seedBaseMove phase).afterTapes word boundary before = after)
    (init : (seedBaseMove phase).initial = seedBaseInitial) (label : (seedBaseMove phase).again = .move phase) :
    EvalsToInTime steinerUnaryForestSeedBaseMachine.step ⟨some (.move phase),seedBaseInitial,before⟩
      (some ⟨(seedBaseMove phase).after,seedBaseInitial,after⟩) (word.length+1) := by
  have on : seedBaseProgram (seedBaseMove phase).again = (seedBaseMove phase).code := by rw [label]; rfl
  have run := (seedBaseMove phase).run (host := seedBaseProgram) on word boundary before input allowed stop
  rw [shape,init,label] at run
  exact run

private def seedBaseSplit (phase : SeedBaseMove) (word tail : List SeedBaseSymbol)
    (before after : Fin 8 → List SeedBaseSymbol) (input : before (seedBaseMove phase).source = word++seedBaseDivider::tail)
    (mark : (seedBaseMove phase).delimiter = some seedBaseDivider) (clean : seedBaseDivider ∉ word)
    (shape : (seedBaseMove phase).afterTapes word (seedBaseDivider::tail) before = after)
    (init : (seedBaseMove phase).initial = seedBaseInitial) (label : (seedBaseMove phase).again = .move phase) :
    EvalsToInTime steinerUnaryForestSeedBaseMachine.step ⟨some (.move phase),seedBaseInitial,before⟩
      (some ⟨(seedBaseMove phase).after,seedBaseInitial,after⟩) (word.length+1) := by
  have allowed (letter : SeedBaseSymbol) (present : letter ∈ word) : (seedBaseMove phase).accept (some letter) = true := by
    have different : letter ≠ seedBaseDivider := fun same => clean (same ▸ present)
    simp [StackPrefixMove.accept,mark,different]
  have stop : (seedBaseMove phase).accept (seedBaseDivider::tail).head? = false := by simp [StackPrefixMove.accept,mark]
  exact seedBaseTransferRun phase word _ before after input allowed stop shape init label

private def seedBaseMoveAll (phase : SeedBaseMove) (word : List SeedBaseSymbol)
    (before after : Fin 8 → List SeedBaseSymbol) (input : before (seedBaseMove phase).source = word)
    (mark : (seedBaseMove phase).delimiter = none) (shape : (seedBaseMove phase).afterTapes word [] before = after)
    (init : (seedBaseMove phase).initial = seedBaseInitial) (label : (seedBaseMove phase).again = .move phase) :
    EvalsToInTime steinerUnaryForestSeedBaseMachine.step ⟨some (.move phase),seedBaseInitial,before⟩
      (some ⟨(seedBaseMove phase).after,seedBaseInitial,after⟩) (word.length+1) := by
  have allowed (letter : SeedBaseSymbol) : (seedBaseMove phase).accept (some letter) = true := by simp [StackPrefixMove.accept,mark]
  exact seedBaseTransferRun phase word [] before after (by simpa only [List.append_nil] using input) (fun letter _ => allowed letter) rfl shape init label

private def seedBasePrepareTrial (input : SteinerForestSeedBaseInput) :
    let tail := seedBaseTallies input.histories++seedBaseDivider::(seedBaseWidth input++seedBaseDivider::seedBaseTail input)
    SeedBaseRun (seedBaseCfg (some (.move .saveTrial)) [] [] [] (encodeSteinerUnaryForestSeedBase input))
      (seedBaseCfg (some seedBaseSubtotalLabel) (seedBaseTrial input) [] [] tail) (2*(seedBaseTrial input).length+2) := by
  let first := seedBaseTrial input
  let tail := seedBaseTallies input.histories++seedBaseDivider::(seedBaseWidth input++seedBaseDivider::seedBaseTail input)
  let before := seedBaseTapes [] [] [] (first++seedBaseDivider::tail)
  let middle := seedBaseTapes [] [] first.reverse tail
  let after := seedBaseTapes first [] [] tail
  have save := seedBaseSplit .saveTrial first tail before middle rfl rfl (seedBaseClean _) (by
      change Function.update (Function.update before (6 : Fin 8) ([]++first.reverse++[])) 7 tail = _
      rw [List.nil_append,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := seedBaseMoveAll .feedTrial first.reverse middle after rfl rfl (by
      change Function.update (Function.update middle (0 : Fin 8) ([]++first.reverse.reverse++[])) 6 [] = _
      rw [List.nil_append,List.reverse_reverse,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedBaseThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change first.length+1+(first.reverse.length+1) ≤ 2*first.length+2
  simp only [List.length_reverse]
  omega

private noncomputable def seedBaseCallTrial (input : SteinerForestSeedBaseInput) (live : List SeedBaseSymbol) :
    let pairs := seedBaseTrialPairs input
    let subtotal := steinerUnaryProductSum pairs
    SeedBaseRun (seedBaseCfg (some seedBaseSubtotalLabel) (seedBaseTrial input) [] [] live)
      (seedBaseCfg (some .double) [] (seedBaseTallies subtotal) [] live) (steinerUnaryProductSteps pairs) := by
  let pairs := seedBaseTrialPairs input
  let raw := encodeSteinerUnaryProductRequests pairs
  let result := encodeSteinerUnaryProductCount (steinerUnaryProductSum pairs)
  let passive := seedBaseTapes [] [] [] live
  have vacant (slot : Fin 5) : passive (seedBaseProductSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedBaseProductSlots seedBaseProductTag .double passive vacant
    (initList SeedBaseProduct raw) 0 raw seedBaseSubtotalLabel seedBaseInitial rfl rfl (fun _ => rfl)
  have finished := StackIndexEmbedding.mountedReturn_mappedSingleton seedBaseProductSlots seedBaseProductTag .double passive vacant
    (haltList SeedBaseProduct result) 4 result .double seedBaseInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedBaseProductSlots seedBaseProductTag .double passive
    (base := SeedBaseProduct.m) (host := seedBaseProgram) (fun _ => rfl) (steinerUnaryProductMachine_run pairs)
  rw [entered,finished] at run
  have before : Function.update passive (seedBaseProductSlots 0) (raw.map seedBaseProductTag.writeSymbol) =
      seedBaseTapes (seedBaseTrial input) [] [] live := by funext slot; fin_cases slot <;> rfl
  have after : Function.update passive (seedBaseProductSlots 4) (result.map seedBaseProductTag.writeSymbol) =
      seedBaseTapes [] (seedBaseTallies (steinerUnaryProductSum pairs)) [] live := by
    change Function.update passive (seedBaseProductSlots 4) (result.map Sum.inr) = _
    rw [show result.map Sum.inr = seedBaseTallies _ from seedBaseTalliesMap _]
    funext slot; fin_cases slot <;> rfl
  rw [before,after] at run
  exact run

private theorem seedBaseUpdate6 (out scratch live word : List SeedBaseSymbol) :
    Function.update (seedBaseTapes [] out scratch live) 6 word = seedBaseTapes [] out word live := by
  funext slot; fin_cases slot <;> rfl

private theorem seedBaseUpdate7 (out scratch live word : List SeedBaseSymbol) :
    Function.update (seedBaseTapes [] out scratch live) 7 word = seedBaseTapes [] out scratch word := by
  funext slot; fin_cases slot <;> rfl

private def seedBaseDoubleBlock (left done : ℕ) (out tail : List SeedBaseSymbol) :
    SeedBaseRun (seedBaseCfg (some .double) [] out (seedBaseTallies done) (seedBaseTallies left++seedBaseDivider::tail))
      (seedBaseCfg (some (.move .saveWidth)) [] out (seedBaseField::seedBaseTallies (done+2*left+1)) tail) (left+1) := by
  induction left generalizing done with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have live : seedBaseTapes [] out (seedBaseTallies done) (seedBaseDivider::tail) 7 = seedBaseDivider::tail := rfl
    have scratch (word : List SeedBaseSymbol) : seedBaseTapes [] out (seedBaseTallies done) word 6 = seedBaseTallies done := rfl
    change some (TM2.stepAux (seedBaseProgram .double) seedBaseInitial
      (seedBaseTapes [] out (seedBaseTallies done) (seedBaseDivider::tail))) = _
    simp only [seedBaseProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,seedBaseRegister,
      seedBaseUpdate7,scratch,seedBaseUpdate6,seedBaseNext,Nat.mul_zero,Nat.add_zero]
    rfl
  | succ left ih =>
    let remainder := seedBaseTallies left++seedBaseDivider::tail
    have first : SeedBaseRun (seedBaseCfg (some .double) [] out (seedBaseTallies done) (seedBaseTally::remainder))
        (seedBaseCfg (some .double) [] out (seedBaseTallies (done+2)) remainder) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have live : seedBaseTapes [] out (seedBaseTallies done) (seedBaseTally::remainder) 7 = seedBaseTally::remainder := rfl
      have scratch (word : List SeedBaseSymbol) : seedBaseTapes [] out (seedBaseTallies done) word 6 = seedBaseTallies done := rfl
      change some (TM2.stepAux (seedBaseProgram .double) seedBaseInitial
        (seedBaseTapes [] out (seedBaseTallies done) (seedBaseTally::remainder))) = _
      simp only [seedBaseProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,seedBaseRegister,
        seedBaseUpdate7,scratch,seedBaseUpdate6,seedBaseNext]
      rfl
    have run := seedBaseThen first (ih (done+2))
    have positions : done+2+2*left+1 = done+2*(left+1)+1 := by omega
    simpa only [remainder,seedBaseTallies,List.replicate_succ,List.cons_append,positions,Nat.add_comm 1] using run

private theorem seedBaseWidth_eq (input : SteinerForestSeedBaseInput) :
    seedBaseWidth input = (encodeSteinerUnaryProductCount input.width++[false]).map Sum.inr := by
  rw [List.map_append,seedBaseTalliesMap]
  rfl

private def seedBaseHead (input : SteinerForestSeedBaseInput) : List SeedBaseSymbol :=
  seedBaseTallies (2*input.histories+1)++seedBaseField::seedBaseWidth input

private theorem seedBasePrepared_eq (input : SteinerForestSeedBaseInput) :
    (encodeSteinerScaledProductRequest (seedBaseScaledRequest input)).map Sum.inr =
      seedBaseHead input++seedBaseTallies (steinerUnaryProductSum (seedBaseTrialPairs input))++seedBaseTail input := by
  let q := steinerUnaryProductSum (seedBaseTrialPairs input)
  change ((encodeSteinerUnaryProductCount (2*input.histories+1)++false::
    ((encodeSteinerUnaryProductCount input.width++false::(encodeSteinerUnaryProductCount q++[false]))++
      encodeSteinerUnaryProductRequests [(1,input.tier)])).map Sum.inr) = _
  simp only [List.map_append,List.map_cons,seedBaseTalliesMap,seedBaseHead,seedBaseWidth,seedBaseTail,
    List.cons_append,List.append_assoc,List.nil_append]
  rfl

private def seedBasePrepareScale (input : SteinerForestSeedBaseInput) :
    let subtotal := seedBaseTallies (steinerUnaryProductSum (seedBaseTrialPairs input))
    let reversed := seedBaseField::seedBaseTallies (2*input.histories+1)
    SeedBaseRun (seedBaseCfg (some (.move .saveWidth)) [] subtotal reversed (seedBaseWidth input++seedBaseDivider::seedBaseTail input))
      (seedBaseCfg (some seedBaseScaleLabel) [] [] [] ((encodeSteinerScaledProductRequest (seedBaseScaledRequest input)).map Sum.inr))
      ((seedBaseWidth input).length+subtotal.length+(seedBaseHead input).length+3) := by
  let subtotal := seedBaseTallies (steinerUnaryProductSum (seedBaseTrialPairs input))
  let W := seedBaseWidth input
  let H := seedBaseHead input
  let T := seedBaseTail input
  let reversed := seedBaseField::seedBaseTallies (2*input.histories+1)
  let before := seedBaseTapes [] subtotal reversed (W++seedBaseDivider::T)
  let saved := seedBaseTapes [] subtotal H.reverse T
  let joined := seedBaseTapes [] [] H.reverse (subtotal++T)
  let after := seedBaseTapes [] [] [] (H++subtotal++T)
  have widthClean : seedBaseDivider ∉ W := by rw [show W = _ from seedBaseWidth_eq input]; exact seedBaseClean _
  have headReverse : W.reverse++reversed = H.reverse := by
    simp only [H,seedBaseHead,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      reversed,seedBaseTallies,List.reverse_replicate]
    rfl
  have save := seedBaseSplit .saveWidth W T before saved rfl rfl widthClean (by
      change Function.update (Function.update before (6 : Fin 8) ([]++W.reverse++reversed)) 7 T = _
      rw [List.nil_append,headReverse]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have subReverse : subtotal.reverse = subtotal := by simp only [subtotal,seedBaseTallies,List.reverse_replicate]
  have feedSubtotal := seedBaseMoveAll .feedSubtotal subtotal saved joined rfl rfl (by
      change Function.update (Function.update saved (7 : Fin 8) ([]++subtotal.reverse++T)) 4 [] = _
      rw [List.nil_append,subReverse]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedHead := seedBaseMoveAll .feedHead H.reverse joined after rfl rfl (by
      change Function.update (Function.update joined (7 : Fin 8) ([]++H.reverse.reverse++(subtotal++T))) 6 [] = _
      rw [List.nil_append,List.reverse_reverse,← List.append_assoc]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  rw [seedBasePrepared_eq]
  have run := seedBaseThen (seedBaseThen save feedSubtotal) feedHead
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change W.length+1+(subtotal.length+1)+(H.reverse.length+1) ≤ W.length+subtotal.length+H.length+3
  simp only [List.length_reverse]
  omega

private noncomputable def seedBaseCallScale (input : SteinerForestSeedBaseInput) :
    let raw := encodeSteinerScaledProductRequest (seedBaseScaledRequest input)
    SeedBaseRun (seedBaseCfg (some seedBaseScaleLabel) [] [] [] (raw.map Sum.inr))
      (seedBaseCfg none [] (steinerUnaryForestSeedBaseAnswer input) [] []) (steinerScaledProductSteps (seedBaseScaledRequest input)+1) := by
  let request := seedBaseScaledRequest input
  let raw := encodeSteinerScaledProductRequest request
  let output := encodeSteinerUnaryProductCount (steinerScaledProduct request)
  let empty := seedBaseTapes [] [] [] []
  have vacant (slot : Fin 6) : empty (seedBaseScaleSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedBaseScaleSlots seedBaseScaleTag .finish empty vacant
    (initList SeedBaseScale raw) 0 raw seedBaseScaleLabel seedBaseInitial rfl rfl (fun _ => rfl)
  have finished := StackIndexEmbedding.mountedReturn_mappedSingleton seedBaseScaleSlots seedBaseScaleTag .finish empty vacant
    (haltList SeedBaseScale output) 4 output .finish seedBaseInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedBaseScaleSlots seedBaseScaleTag .finish empty
    (base := SeedBaseScale.m) (host := seedBaseProgram) (fun _ => rfl) (steinerScaledProductMachine_run request)
  rw [entered,finished] at run
  have before : Function.update empty (seedBaseScaleSlots 0) (raw.map seedBaseScaleTag.writeSymbol) =
      seedBaseTapes [] [] [] (raw.map Sum.inr) := by funext slot; fin_cases slot <;> rfl
  have after : Function.update empty (seedBaseScaleSlots 4) (output.map seedBaseScaleTag.writeSymbol) =
      seedBaseTapes [] (steinerUnaryForestSeedBaseAnswer input) [] [] := by
    change Function.update empty (seedBaseScaleSlots 4) (output.map Sum.inr) = _
    rw [show output.map Sum.inr = seedBaseTallies (steinerScaledProduct request) from seedBaseTalliesMap _,
      show steinerScaledProduct request = steinerForestSeedBaseValue input from seedBaseScaledValue input]
    funext slot; fin_cases slot <;> rfl
  rw [before,after] at run
  have done : SeedBaseRun (seedBaseCfg (some .finish) [] (steinerUnaryForestSeedBaseAnswer input) [] [])
      (seedBaseCfg none [] (steinerUnaryForestSeedBaseAnswer input) [] []) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact seedBaseThen run done

private noncomputable def seedBaseProductClock : Polynomial ℕ := steinerUnaryProductMachine_polytime.time
private noncomputable def seedBaseScaleClock : Polynomial ℕ := steinerScaledProductMachine_polytime.time

private theorem seedBaseProductClock_eval (X : ℕ) : seedBaseProductClock.eval X = X^2+4*X+1 := by
  change (Polynomial.X^2+Polynomial.C 4*Polynomial.X+Polynomial.C 1).eval X = _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private theorem seedBaseScaleClock_eval (X : ℕ) : seedBaseScaleClock.eval X = X^3+7*X^2+19*X+12 := by
  change (Polynomial.X^3+Polynomial.C 7*Polynomial.X^2+Polynomial.C 19*Polynomial.X+Polynomial.C 12).eval X = _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private theorem seedBasePolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

/-- The scaled-product input fits in a polynomial in the original prepared unary input. -/
noncomputable def steinerUnaryForestSeedBaseInputFrame : Polynomial ℕ :=
  seedBaseProductClock+Polynomial.C 2*Polynomial.X+Polynomial.C 2

private theorem seedBaseRawLength (input : SteinerForestSeedBaseInput) : (encodeSteinerUnaryForestSeedBase input).length =
    (seedBaseTrial input).length+input.histories+(seedBaseWidth input).length+(seedBaseTail input).length+3 := by
  simp only [encodeSteinerUnaryForestSeedBase,List.length_append,List.length_cons,seedBaseTallies,List.length_replicate]
  omega

private theorem seedBaseHeadLength (input : SteinerForestSeedBaseInput) : (seedBaseHead input).length = (seedBaseWidth input).length+2*input.histories+2 := by
  simp only [seedBaseHead,List.length_append,List.length_cons,seedBaseTallies,List.length_replicate]
  omega

private theorem seedBaseProductClock_le (input : SteinerForestSeedBaseInput) : steinerUnaryProductSteps (seedBaseTrialPairs input) ≤
    seedBaseProductClock.eval (encodeSteinerUnaryForestSeedBase input).length := by
  let q := encodeSteinerUnaryProductRequests (seedBaseTrialPairs input)
  have same : q.length = (seedBaseTrial input).length := (List.length_map _).symm
  have first : steinerUnaryProductSteps (seedBaseTrialPairs input) ≤ seedBaseProductClock.eval q.length := by
    rw [seedBaseProductClock_eval]
    exact steinerUnaryProductSteps_le _
  have fits : q.length ≤ (encodeSteinerUnaryForestSeedBase input).length := by rw [seedBaseRawLength]; omega
  exact first.trans (seedBasePolyMono _ fits)

private theorem seedBasePreparedLength (input : SteinerForestSeedBaseInput) :
    (encodeSteinerScaledProductRequest (seedBaseScaledRequest input)).length ≤
      steinerUnaryForestSeedBaseInputFrame.eval (encodeSteinerUnaryForestSeedBase input).length := by
  let X := (encodeSteinerUnaryForestSeedBase input).length
  let q := steinerUnaryProductSum (seedBaseTrialPairs input)
  have cost := seedBaseProductClock_le input
  change _ ≤ seedBaseProductClock.eval X at cost
  have sumLe : 2*q ≤ steinerUnaryProductSteps (seedBaseTrialPairs input) := steinerUnaryProductSum_twice_le_steps _
  have Xshape : X = (seedBaseTrial input).length+input.histories+(seedBaseWidth input).length+(seedBaseTail input).length+3 :=
    seedBaseRawLength input
  have ready := congrArg List.length (seedBasePrepared_eq input)
  simp only [List.length_map,List.length_append,seedBaseTallies,List.length_replicate,seedBaseHeadLength] at ready
  change _ ≤ steinerUnaryForestSeedBaseInputFrame.eval X
  simp only [steinerUnaryForestSeedBaseInputFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change (encodeSteinerScaledProductRequest (seedBaseScaledRequest input)).length = _+q+_ at ready
  omega

private theorem seedBaseScaleClock_le (input : SteinerForestSeedBaseInput) : steinerScaledProductSteps (seedBaseScaledRequest input) ≤
    seedBaseScaleClock.eval (steinerUnaryForestSeedBaseInputFrame.eval (encodeSteinerUnaryForestSeedBase input).length) := by
  let request := seedBaseScaledRequest input
  let raw := encodeSteinerScaledProductRequest request
  have first : steinerScaledProductSteps request ≤ seedBaseScaleClock.eval raw.length := by
    rw [seedBaseScaleClock_eval]
    exact steinerScaledProductSteps_le request
  exact first.trans (seedBasePolyMono _ (seedBasePreparedLength input))

/-- The time polynomial accounts for both mounted multiplications and all unary framing work. -/
noncomputable def steinerUnaryForestSeedBaseClock : Polynomial ℕ :=
  seedBaseProductClock+seedBaseScaleClock.comp steinerUnaryForestSeedBaseInputFrame+
    steinerUnaryForestSeedBaseInputFrame+Polynomial.C 4*Polynomial.X+Polynomial.C 7

/-- The two native arithmetic stages and the live doubling pass return the exact seed position. -/
noncomputable def steinerUnaryForestSeedBaseMachine_run (input : SteinerForestSeedBaseInput) :
    let raw := encodeSteinerUnaryForestSeedBase input
    TM2OutputsInTime steinerUnaryForestSeedBaseMachine raw (some (steinerUnaryForestSeedBaseAnswer input))
      (steinerUnaryForestSeedBaseClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedBase input
  let X := raw.length
  let pairs := seedBaseTrialPairs input
  let q := steinerUnaryProductSum pairs
  let A := (seedBaseTrial input).length
  let W := (seedBaseWidth input).length
  let H := (seedBaseHead input).length
  let subtotalWord := seedBaseTallies q
  let body := seedBaseWidth input++seedBaseDivider::seedBaseTail input
  let request := seedBaseScaledRequest input
  have prepareTrial := seedBasePrepareTrial input
  have trial := seedBaseCallTrial input (seedBaseTallies input.histories++seedBaseDivider::body)
  have double := seedBaseDoubleBlock input.histories 0 subtotalWord body
  simp only [Nat.zero_add] at double
  have prepareScale := seedBasePrepareScale input
  have scale := seedBaseCallScale input
  have run := seedBaseThen (seedBaseThen (seedBaseThen (seedBaseThen prepareTrial trial) double) prepareScale) scale
  have first : seedBaseCfg (some (.move .saveTrial)) [] [] [] raw = initList steinerUnaryForestSeedBaseMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (SeedBaseLabel.move .saveTrial)) seedBaseInitial)
    funext slot; fin_cases slot <;> rfl
  have final : seedBaseCfg none [] (steinerUnaryForestSeedBaseAnswer input) [] [] =
      haltList steinerUnaryForestSeedBaseMachine (steinerUnaryForestSeedBaseAnswer input) := by
    apply congrArg (TM2.Cfg.mk none seedBaseInitial)
    funext slot; fin_cases slot <;> rfl
  change SeedBaseRun (seedBaseCfg (some (.move .saveTrial)) [] [] [] raw)
    (seedBaseCfg none [] (steinerUnaryForestSeedBaseAnswer input) [] [])
    (2*A+2+steinerUnaryProductSteps pairs+(input.histories+1)+(W+subtotalWord.length+H+3)+(steinerScaledProductSteps request+1)) at run
  rw [first,final] at run
  have shape : X = A+input.histories+W+(seedBaseTail input).length+3 := seedBaseRawLength input
  have scaledShape := congrArg List.length (seedBasePrepared_eq input)
  simp only [List.length_map,List.length_append] at scaledShape
  change (encodeSteinerScaledProductRequest request).length = H+subtotalWord.length+_ at scaledShape
  have frame := seedBasePreparedLength input
  change (encodeSteinerScaledProductRequest request).length ≤ steinerUnaryForestSeedBaseInputFrame.eval X at frame
  have firstTime : steinerUnaryProductSteps pairs ≤ seedBaseProductClock.eval X := seedBaseProductClock_le input
  have scaledTime : steinerScaledProductSteps request ≤ seedBaseScaleClock.eval (steinerUnaryForestSeedBaseInputFrame.eval X) :=
    seedBaseScaleClock_le input
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change _ ≤ steinerUnaryForestSeedBaseClock.eval X
  simp only [steinerUnaryForestSeedBaseClock,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

noncomputable def steinerUnaryForestSeedBaseMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestSeedBase id steinerUnaryForestSeedBaseAnswer where
  tm := steinerUnaryForestSeedBaseMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestSeedBaseClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestSeedBaseMachine_run input

/-- The unary offset can be retained in a polynomial-size tape frame. -/
noncomputable def steinerUnaryForestSeedBaseFrame : Polynomial ℕ := seedBaseScaleClock.comp steinerUnaryForestSeedBaseInputFrame

theorem steinerUnaryForestSeedBaseAnswer_length_le (input : SteinerForestSeedBaseInput) :
    (steinerUnaryForestSeedBaseAnswer input).length ≤
      steinerUnaryForestSeedBaseFrame.eval (encodeSteinerUnaryForestSeedBase input).length := by
  have clock := seedBaseScaleClock_le input
  have actual : steinerForestSeedBaseValue input ≤ steinerScaledProductSteps (seedBaseScaledRequest input) := by
    rw [← seedBaseScaledValue input]
    change steinerUnaryProductSum (seedBaseScaledRequest input).2*(seedBaseScaledRequest input).1 ≤ _
    unfold steinerScaledProductSteps
    dsimp only
    rw [Nat.mul_comm (steinerUnaryProductSum (seedBaseScaledRequest input).2),Nat.mul_assoc]
    omega
  simp only [steinerUnaryForestSeedBaseAnswer,seedBaseTallies,List.length_replicate,
    steinerUnaryForestSeedBaseFrame,Polynomial.eval_comp]
  exact actual.trans clock

end OnlineReachabilityPreservers
