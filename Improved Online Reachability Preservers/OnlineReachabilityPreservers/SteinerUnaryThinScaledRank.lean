import OnlineReachabilityPreservers.SteinerBinaryToUnaryMachine
import OnlineReachabilityPreservers.SteinerUnaryQuotientMachine
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Re-encode one sampled rank using the exact quotient of its scaled numerator. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinScaleWord := List (Option Bool)
private abbrev ThinScalePort := Fin 10
private abbrev ThinScaleBinary := steinerBinaryToUnaryMachine
private abbrev ThinScaleProduct := steinerUnaryProductMachine
private abbrev ThinScaleQuotient := steinerUnaryQuotientMachine
private abbrev ThinScaleEncode := steinerUnaryBinaryWordMachine

private instance : Fintype ThinScaleBinary.Λ := ThinScaleBinary.ΛFin
private instance : Fintype ThinScaleProduct.Λ := ThinScaleProduct.ΛFin
private instance : Fintype ThinScaleQuotient.Λ := ThinScaleQuotient.ΛFin
private instance : Fintype ThinScaleEncode.Λ := ThinScaleEncode.ΛFin
private instance : Fintype ThinScaleBinary.σ := ThinScaleBinary.σFin
private instance : Fintype ThinScaleProduct.σ := ThinScaleProduct.σFin
private instance : Fintype ThinScaleQuotient.σ := ThinScaleQuotient.σFin
private instance : Fintype ThinScaleEncode.σ := ThinScaleEncode.σFin

private inductive ThinScaleFactor where
  | numerator
  | denominator
  deriving DecidableEq

private instance : Fintype ThinScaleFactor where
  elems := {.numerator,.denominator}
  complete factor := by cases factor <;> simp

private inductive ThinScaleLabel where
  | binary (state : ThinScaleBinary.Λ)
  | mark (factor : ThinScaleFactor)
  | copy (factor : ThinScaleFactor)
  | restore (factor : ThinScaleFactor)
  | prepend
  | move
  | product (state : ThinScaleProduct.Λ)
  | quotient (state : ThinScaleQuotient.Λ)
  | encode (state : ThinScaleEncode.Λ)
  | finish
  deriving Fintype

private structure ThinScaleRegister where
  seen : Option (Option Bool)
  binary : ThinScaleBinary.σ
  product : ThinScaleProduct.σ
  quotient : ThinScaleQuotient.σ
  encode : ThinScaleEncode.σ
  deriving Fintype

private abbrev ThinScaleProgram := StackMachineTag.Program ThinScalePort (Option Bool) ThinScaleLabel ThinScaleRegister

private def thinScaleInitial : ThinScaleRegister :=
  ⟨none,ThinScaleBinary.initialState,ThinScaleProduct.initialState,ThinScaleQuotient.initialState,ThinScaleEncode.initialState⟩
private def thinScaleBinarySlots : Fin 4 ↪ ThinScalePort := ⟨![0,1,2,3],by decide⟩
private def thinScaleProductSlots : Fin 5 ↪ ThinScalePort := ⟨![4,1,2,3,5],by decide⟩
private def thinScaleQuotientSlots : Fin 4 ↪ ThinScalePort := ⟨![5,1,2,3],by decide⟩
private def thinScaleEncodeSlots : Fin 4 ↪ ThinScalePort := ⟨![5,1,2,6],by decide⟩
private def thinScaleProductEntry : ThinScaleLabel := .product ThinScaleProduct.main
private def thinScaleQuotientEntry : ThinScaleLabel := .quotient ThinScaleQuotient.main
private def thinScaleEncodeEntry : ThinScaleLabel := .encode ThinScaleEncode.main

private def thinScaleBinaryTag : StackMachineTag Bool (Option Bool) ThinScaleBinary.Λ ThinScaleLabel ThinScaleBinary.σ
    ThinScaleRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister := fun r => { thinScaleInitial with binary := r }
  readRegister := ThinScaleRegister.binary
  writeLabel := .binary
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScaleProductTag : StackMachineTag Bool (Option Bool) ThinScaleProduct.Λ ThinScaleLabel ThinScaleProduct.σ
    ThinScaleRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister := fun r => { thinScaleInitial with product := r }
  readRegister := ThinScaleRegister.product
  writeLabel := .product
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScaleQuotientTag : StackMachineTag (Option Bool) (Option Bool) ThinScaleQuotient.Λ ThinScaleLabel
    ThinScaleQuotient.σ ThinScaleRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => { thinScaleInitial with quotient := r }
  readRegister := ThinScaleRegister.quotient
  writeLabel := .quotient
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScaleEncodeTag : StackMachineTag Bool (Option Bool) ThinScaleEncode.Λ ThinScaleLabel ThinScaleEncode.σ
    ThinScaleRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister := fun r => { thinScaleInitial with encode := r }
  readRegister := ThinScaleRegister.encode
  writeLabel := .encode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScaleSource : ThinScaleFactor → ThinScalePort
  | .numerator => 8
  | .denominator => 7

private def thinScaleDestination : ThinScaleFactor → ThinScalePort
  | .numerator => 4
  | .denominator => 5

private def thinScaleMark : ThinScaleFactor → Option Bool
  | .numerator => some false
  | .denominator => none

private def thinScaleNext : ThinScaleFactor → ThinScaleLabel
  | .numerator => .prepend
  | .denominator => thinScaleQuotientEntry

private def thinScaleRemember (word : Option (Option Bool)) : ThinScaleRegister :=
  { thinScaleInitial with seen := word }

private def thinScaleCopy (factor : ThinScaleFactor) :
    StackWordCopy ThinScalePort (Option Bool) ThinScaleLabel ThinScaleRegister where
  source := thinScaleSource factor
  scratch := 9
  destination := thinScaleDestination factor
  source_scratch := by cases factor <;> decide
  source_destination := by cases factor <;> decide
  scratch_destination := by cases factor <;> decide
  scan := .copy factor
  restore := .restore factor
  after := some (thinScaleNext factor)
  initial := thinScaleInitial
  record := thinScaleRemember
  read := ThinScaleRegister.seen
  read_record _ := rfl

private def thinScaleMove :
    StackPrefixMove ThinScalePort (Option Bool) ThinScaleLabel ThinScaleRegister where
  source := 2
  destination := 4
  apart := by decide
  delimiter := none
  insert := []
  again := .move
  after := some thinScaleProductEntry
  initial := thinScaleInitial
  record := thinScaleRemember
  read := ThinScaleRegister.seen
  read_record _ := rfl

private def thinScaleProgram : ThinScaleLabel → ThinScaleProgram
  | .binary state => StackIndexEmbedding.statement thinScaleBinarySlots
      (thinScaleBinaryTag.returningStatement (.mark .numerator) (ThinScaleBinary.m state))
  | .mark factor => push (thinScaleDestination factor) (fun _ => thinScaleMark factor)
      (goto (fun _ => .copy factor))
  | .copy factor => (thinScaleCopy factor).scanCode
  | .restore factor => (thinScaleCopy factor).restorePart.code
  | .prepend => push 4 (fun _ => some false) (goto (fun _ => .move))
  | .move => thinScaleMove.code
  | .product state => StackIndexEmbedding.statement thinScaleProductSlots
      (thinScaleProductTag.returningStatement (.mark .denominator) (ThinScaleProduct.m state))
  | .quotient state => StackIndexEmbedding.statement thinScaleQuotientSlots
      (thinScaleQuotientTag.returningStatement thinScaleEncodeEntry (ThinScaleQuotient.m state))
  | .encode state => StackIndexEmbedding.statement thinScaleEncodeSlots
      (thinScaleEncodeTag.returningStatement .finish (ThinScaleEncode.m state))
  | .finish => halt

/-- Compute the natural quotient `B*r/A` from a low-first rank and saved unary factors, with zero quotient at `A=0`. -/
abbrev steinerUnaryThinScaledRankMachine : FinTM2 where
  K := ThinScalePort
  k₀ := 0
  k₁ := 6
  Γ _ := Option Bool
  Λ := ThinScaleLabel
  σ := ThinScaleRegister
  main := .binary ThinScaleBinary.main
  initialState := thinScaleInitial
  m := thinScaleProgram

private abbrev ThinScaleHost := steinerUnaryThinScaledRankMachine
private abbrev ThinScaleRun (first last : ThinScaleHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinScaleHost.step first (some last) time

private def thinScaleTallies (n : ℕ) : ThinScaleWord := List.replicate n (some true)

private def thinScaleBase (A B : ℕ) : ThinScalePort → ThinScaleWord :=
  ![[],[],[],[],[],[],[],thinScaleTallies A,thinScaleTallies B,[]]

private def thinScaleCfg (phase : Option ThinScaleLabel) (tapes : ThinScalePort → ThinScaleWord) :
    ThinScaleHost.Cfg := ⟨phase,thinScaleInitial,tapes⟩

private def thinScaleAt (phase : Option ThinScaleLabel) (A B : ℕ) (port : ThinScalePort) (word : ThinScaleWord) :
    ThinScaleHost.Cfg := thinScaleCfg phase (Function.update (thinScaleBase A B) port word)

def steinerUnaryThinScaledRankStart (bits : List Bool) (A B : ℕ) : ThinScaleHost.Cfg :=
  thinScaleAt (some ThinScaleHost.main) A B 0 (bits.map some)

def steinerUnaryThinScaledRankHalted (rank A B : ℕ) : ThinScaleHost.Cfg :=
  thinScaleAt none A B 6 ((B*rank/A).bits.map some)

private def thinScaleThen {first middle last : ThinScaleHost.Cfg} {x y : ℕ}
    (before : ThinScaleRun first middle x) (after : ThinScaleRun middle last y) : ThinScaleRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinScaleAnchor {K C L S : Type} [DecidableEq K] (slot : K ↪ ThinScalePort)
    (tag : StackMachineTag C (Option Bool) L ThinScaleLabel S ThinScaleRegister) (returnTo : ThinScaleLabel)
    (A B : ℕ) (empty : ∀ i, thinScaleBase A B (slot i)=[]) (cfg : TM2.Cfg (fun _ : K => C) L S)
    (port : K) (word : List C) (phase : ThinScaleLabel)
    (label : (tag.returningConfiguration returnTo cfg).l=some phase)
    (state : tag.writeRegister cfg.var=thinScaleInitial)
    (chart : ∀ k, cfg.stk k=if k=port then word else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (thinScaleBase A B) cfg =
      thinScaleAt (some phase) A B (slot port) (word.map tag.writeSymbol) :=
  StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo (thinScaleBase A B) empty cfg port word
    phase thinScaleInitial label state chart

private theorem thinScaleMappedTallies (n : ℕ) :
    (encodeSteinerUnaryProductCount n).map some = thinScaleTallies n := by
  change (List.replicate n true).map some=_
  rw [List.map_replicate]
  rfl

private noncomputable def thinScaleRead (bits : List Bool) (A B : ℕ) :
    ThinScaleRun (steinerUnaryThinScaledRankStart bits A B)
      (thinScaleAt (some (.mark .numerator)) A B 2 (thinScaleTallies (binaryWordValue bits)))
      (4*bits.length+3*binaryWordValue bits+2) := by
  let word := encodeSteinerUnaryProductCount (binaryWordValue bits)
  let input := initList ThinScaleBinary bits
  let output := haltList ThinScaleBinary word
  have empty (i : Fin 4) : thinScaleBase A B (thinScaleBinarySlots i)=[] := by fin_cases i <;> rfl
  have first := thinScaleAnchor thinScaleBinarySlots thinScaleBinaryTag (.mark .numerator) A B empty input 0 bits
    ThinScaleHost.main rfl rfl (by intro i; fin_cases i <;> rfl)
  have last := thinScaleAnchor thinScaleBinarySlots thinScaleBinaryTag (.mark .numerator) A B empty output 2 word
    (.mark .numerator) rfl rfl (by intro i; fin_cases i <;> rfl)
  have read := steinerBinaryToUnaryMachine_run bits
  change EvalsToInTime ThinScaleBinary.step input (some output) _ at read
  have lift := StackIndexEmbedding.mountedReturn_run thinScaleBinarySlots thinScaleBinaryTag (.mark .numerator)
    (thinScaleBase A B) (base := ThinScaleBinary.m) (host := thinScaleProgram) (fun _ => rfl) read
  rw [first,last] at lift
  change ThinScaleRun _ (thinScaleAt (some (.mark .numerator)) A B 2 (word.map some)) _ at lift
  rw [show word.map some=thinScaleTallies (binaryWordValue bits) from thinScaleMappedTallies _] at lift
  have bound := steinerBinaryToUnarySteps_eq bits
  exact ⟨lift.toEvalsTo,lift.steps_le_m.trans (by omega)⟩


private def thinScaleCopyMarked (factor : ThinScaleFactor) (count : ℕ) (tapes : ThinScalePort → ThinScaleWord)
    (source : tapes (thinScaleSource factor)=thinScaleTallies count) (scratch : tapes 9=[]) :
    let destination := thinScaleDestination factor
    ThinScaleRun (thinScaleCfg (some (.mark factor)) tapes)
      (thinScaleCfg (some (thinScaleNext factor))
        (Function.update tapes destination (thinScaleTallies count++thinScaleMark factor::tapes destination)))
      (2*count+3) := by
  intro destination
  let marked := Function.update tapes destination (thinScaleMark factor::tapes destination)
  have step : ThinScaleRun (thinScaleCfg (some (.mark factor)) tapes)
      (thinScaleCfg (some (.copy factor)) marked) 1 := by
    cases factor <;> exact ⟨⟨1,rfl⟩,le_rfl⟩
  let copy := thinScaleCopy factor
  have fromSource : marked copy.source=thinScaleTallies count := by
    change Function.update tapes destination _ (thinScaleSource factor)=_
    have apart : thinScaleSource factor≠destination := copy.source_destination
    rw [Function.update_of_ne apart,source]
  have clearScratch : marked copy.scratch=[] := by
    change Function.update tapes destination _ 9=[]
    have apart : (9 : ThinScalePort)≠destination := copy.scratch_destination
    rw [Function.update_of_ne apart,scratch]
  have copied := copy.run (host := thinScaleProgram) rfl rfl (thinScaleTallies count) marked fromSource clearScratch
  change ThinScaleRun (thinScaleCfg (some (.copy factor)) marked)
    (thinScaleCfg (some (thinScaleNext factor)) (Function.update marked destination
      ((thinScaleTallies count).reverse++marked destination))) (2*(thinScaleTallies count).length+2) at copied
  have after : Function.update marked destination ((thinScaleTallies count).reverse++marked destination) =
      Function.update tapes destination (thinScaleTallies count++thinScaleMark factor::tapes destination) := by
    simp only [marked,thinScaleTallies,List.reverse_replicate,Function.update_self,Function.update_idem]
  rw [after,show (thinScaleTallies count).length=count from List.length_replicate] at copied
  have joined := thinScaleThen step copied
  rw [show 1+(2*count+2)=2*count+3 by omega] at joined
  exact joined

private def thinScaleProductWord (r B : ℕ) : ThinScaleWord :=
  thinScaleTallies r++some false::(thinScaleTallies B++[some false])

private theorem thinScaleProductWord_encoded (r B : ℕ) :
    (encodeSteinerUnaryProductRequests [(r,B)]).map some=thinScaleProductWord r B := by
  change ((List.replicate r true++false::(List.replicate B true++[false]))++[]).map some=_
  simp only [List.append_nil,List.map_append,List.map_cons,List.map_replicate,List.map_nil]
  rfl

private def thinScalePrepareProduct (r A B : ℕ) :
    ThinScaleRun (thinScaleAt (some (.mark .numerator)) A B 2 (thinScaleTallies r))
      (thinScaleAt (some thinScaleProductEntry) A B 4 (thinScaleProductWord r B)) (r+2*B+5) := by
  let base := thinScaleBase A B
  let live := Function.update base 2 (thinScaleTallies r)
  let bottom := thinScaleTallies B++[some false]
  let before := Function.update live 4 bottom
  let withMark := Function.update live 4 (some false::bottom)
  have copied := thinScaleCopyMarked .numerator B live rfl rfl
  have start : ThinScaleRun (thinScaleAt (some (.mark .numerator)) A B 2 (thinScaleTallies r))
      (thinScaleCfg (some .prepend) before) (2*B+3) := copied
  have mark : ThinScaleRun (thinScaleCfg (some .prepend) before)
      (thinScaleCfg (some .move) withMark) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some ⟨some ThinScaleLabel.move,thinScaleInitial,Function.update before 4 (some false::before 4)⟩ =
      some (thinScaleCfg (some .move) withMark)
    rw [show before 4=bottom from Function.update_self ..]
    simp only [before,withMark,Function.update_idem]
    rfl
  have move := thinScaleMove.runAll (host := thinScaleProgram) rfl (thinScaleTallies r) withMark rfl rfl
  have after : thinScaleMove.afterTapes (thinScaleTallies r) [] withMark =
      Function.update base 4 (thinScaleProductWord r B) := by
    change Function.update (Function.update withMark 4 ([]++(thinScaleTallies r).reverse++withMark 4)) 2 [].tail=_
    rw [show withMark 4=some false::bottom from Function.update_self ..,List.nil_append,
      show (thinScaleTallies r).reverse=thinScaleTallies r by simp only [thinScaleTallies,List.reverse_replicate]]
    funext i
    fin_cases i <;> rfl
  rw [after,show (thinScaleTallies r).length=r from List.length_replicate] at move
  have all := thinScaleThen (thinScaleThen start mark) move
  rw [show (2*B+3)+1+(r+1)=r+2*B+5 by omega] at all
  exact all

private noncomputable def thinScaleMultiply (r A B : ℕ) :
    ThinScaleRun (thinScaleAt (some thinScaleProductEntry) A B 4 (thinScaleProductWord r B))
      (thinScaleAt (some (.mark .denominator)) A B 5 (thinScaleTallies (B*r))) (2*(B*r)+4*r+2*B+5) := by
  let operands := [(r,B)]
  let query := encodeSteinerUnaryProductRequests operands
  let word := encodeSteinerUnaryProductCount (B*r)
  let input := initList ThinScaleProduct query
  let output := haltList ThinScaleProduct word
  have empty (i : Fin 5) : thinScaleBase A B (thinScaleProductSlots i)=[] := by fin_cases i <;> rfl
  have first := thinScaleAnchor thinScaleProductSlots thinScaleProductTag (.mark .denominator) A B empty input 0 query
    thinScaleProductEntry rfl rfl (by intro i; fin_cases i <;> rfl)
  have last := thinScaleAnchor thinScaleProductSlots thinScaleProductTag (.mark .denominator) A B empty output 4 word
    (.mark .denominator) rfl rfl (by intro i; fin_cases i <;> rfl)
  have read := steinerUnaryProductMachine_run operands
  have value : steinerUnaryProductSum operands=B*r := by
    simp only [operands,steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_comm]
  rw [value] at read
  change EvalsToInTime ThinScaleProduct.step input (some output) _ at read
  have lift := StackIndexEmbedding.mountedReturn_run thinScaleProductSlots thinScaleProductTag (.mark .denominator)
    (thinScaleBase A B) (base := ThinScaleProduct.m) (host := thinScaleProgram) (fun _ => rfl) read
  rw [first,last] at lift
  change ThinScaleRun (thinScaleAt (some thinScaleProductEntry) A B 4 (query.map some))
    (thinScaleAt (some (.mark .denominator)) A B 5 (word.map some)) _ at lift
  rw [show query.map some=thinScaleProductWord r B from thinScaleProductWord_encoded r B,
    show word.map some=thinScaleTallies (B*r) from thinScaleMappedTallies _] at lift
  have cost : steinerUnaryProductSteps operands=2*(B*r)+4*r+2*B+5 := by
    simp only [operands,steinerUnaryProductSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      steinerUnaryProductPairSteps]
    ring
  rw [cost] at lift
  exact lift

private def thinScalePrepareQuotient (value A B : ℕ) :
    ThinScaleRun (thinScaleAt (some (.mark .denominator)) A B 5 (thinScaleTallies value))
      (thinScaleAt (some thinScaleQuotientEntry) A B 5 (encodeSteinerUnaryQuotient (value,A))) (2*A+3) := by
  let tapes := Function.update (thinScaleBase A B) 5 (thinScaleTallies value)
  have copied := thinScaleCopyMarked .denominator A tapes rfl rfl
  have after : Function.update tapes 5 (thinScaleTallies A++none::tapes 5) =
      Function.update (thinScaleBase A B) 5 (encodeSteinerUnaryQuotient (value,A)) := by
    rw [show tapes 5=thinScaleTallies value from Function.update_self ..]
    simp only [tapes,Function.update_idem]
    rfl
  change ThinScaleRun _ (thinScaleCfg (some thinScaleQuotientEntry)
    (Function.update tapes 5 (thinScaleTallies A++none::tapes 5))) _ at copied
  rw [after] at copied
  exact copied

private noncomputable def thinScaleDivide (value A B : ℕ) :
    ThinScaleRun (thinScaleAt (some thinScaleQuotientEntry) A B 5 (encodeSteinerUnaryQuotient (value,A)))
      (thinScaleAt (some thinScaleEncodeEntry) A B 5 (thinScaleTallies (value/A))) (6*(A+value+1)+8) := by
  let word := encodeSteinerUnaryQuotient (value,A)
  let answer := steinerUnaryQuotientAnswer (value,A)
  let input := initList ThinScaleQuotient word
  let output := haltList ThinScaleQuotient answer
  have empty (i : Fin 4) : thinScaleBase A B (thinScaleQuotientSlots i)=[] := by fin_cases i <;> rfl
  have first := thinScaleAnchor thinScaleQuotientSlots thinScaleQuotientTag thinScaleEncodeEntry A B empty input 0 word
    thinScaleQuotientEntry rfl rfl (by intro i; fin_cases i <;> rfl)
  have last := thinScaleAnchor thinScaleQuotientSlots thinScaleQuotientTag thinScaleEncodeEntry A B empty output 0 answer
    thinScaleEncodeEntry rfl rfl (by intro i; fin_cases i <;> rfl)
  have read := steinerUnaryQuotientMachine_run (value,A)
  change EvalsToInTime ThinScaleQuotient.step input (some output) _ at read
  have lift := StackIndexEmbedding.mountedReturn_run thinScaleQuotientSlots thinScaleQuotientTag thinScaleEncodeEntry
    (thinScaleBase A B) (base := ThinScaleQuotient.m) (host := thinScaleProgram) (fun _ => rfl) read
  rw [first,last] at lift
  change ThinScaleRun (thinScaleAt (some thinScaleQuotientEntry) A B 5 (word.map id))
    (thinScaleAt (some thinScaleEncodeEntry) A B 5 (answer.map id)) _ at lift
  rw [List.map_id,List.map_id] at lift
  have length : word.length=A+value+1 := by
    change (thinScaleTallies A++none::thinScaleTallies value).length=_
    simp only [List.length_append,List.length_cons,thinScaleTallies,List.length_replicate,Nat.add_assoc]
  rw [length] at lift
  exact lift

private noncomputable def thinScaleToBits (r A B : ℕ) :
    let q := B*r/A
    ThinScaleRun (thinScaleAt (some thinScaleEncodeEntry) A B 5 (thinScaleTallies q))
      (steinerUnaryThinScaledRankHalted r A B) (4*q+3) := by
  intro q
  let word := encodeSteinerUnaryProductCount q
  let input := initList ThinScaleEncode word
  let output := haltList ThinScaleEncode q.bits
  have empty (i : Fin 4) : thinScaleBase A B (thinScaleEncodeSlots i)=[] := by fin_cases i <;> rfl
  have first := thinScaleAnchor thinScaleEncodeSlots thinScaleEncodeTag .finish A B empty input 0 word
    thinScaleEncodeEntry rfl rfl (by intro i; fin_cases i <;> rfl)
  have last := thinScaleAnchor thinScaleEncodeSlots thinScaleEncodeTag .finish A B empty output 3 q.bits
    .finish rfl rfl (by intro i; fin_cases i <;> rfl)
  have read := steinerUnaryBinaryWordMachine_run q
  change EvalsToInTime ThinScaleEncode.step input (some output) _ at read
  have lift := StackIndexEmbedding.mountedReturn_run thinScaleEncodeSlots thinScaleEncodeTag .finish
    (thinScaleBase A B) (base := ThinScaleEncode.m) (host := thinScaleProgram) (fun _ => rfl) read
  rw [first,last] at lift
  change ThinScaleRun (thinScaleAt (some thinScaleEncodeEntry) A B 5 (word.map some))
    (thinScaleAt (some .finish) A B 6 (q.bits.map some)) _ at lift
  rw [show word.map some=thinScaleTallies q from thinScaleMappedTallies _] at lift
  have done : ThinScaleRun (thinScaleAt (some .finish) A B 6 (q.bits.map some))
      (steinerUnaryThinScaledRankHalted r A B) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinScaleThen lift done
  change ThinScaleRun _ _ ((4*q+2)+1) at run
  rw [show (4*q+2)+1=4*q+3 by omega] at run
  exact run

/-- Decode the rank, compute the product and quotient, and return the canonical low-first rank. -/
noncomputable def steinerUnaryThinScaledRankMachine_run (word : List Bool) (A B : ℕ) :
    let r := binaryWordValue word
    let q := B*r/A
    ThinScaleRun (steinerUnaryThinScaledRankStart word A B) (steinerUnaryThinScaledRankHalted r A B)
      (4*word.length+8*(B*r)+8*r+4*B+8*A+4*q+32) := by
  intro r q
  have read := thinScaleRead word A B
  have made := thinScalePrepareProduct r A B
  have product := thinScaleMultiply r A B
  have divisor := thinScalePrepareQuotient (B*r) A B
  have divided := thinScaleDivide (B*r) A B
  have encode := thinScaleToBits r A B
  have run := thinScaleThen (thinScaleThen (thinScaleThen (thinScaleThen (thinScaleThen read made) product) divisor) divided) encode
  rw [show (4*word.length+3*r+2)+(r+2*B+5)+(2*(B*r)+4*r+2*B+5)+(2*A+3)+(6*(A+B*r+1)+8)+(4*q+3) =
    4*word.length+8*(B*r)+8*r+4*B+8*A+4*q+32 by ring] at run
  exact run

/-- At return both unary factors are restored and only the encoded rank is live on the work tapes. -/
theorem steinerUnaryThinScaledRankHalted_tapes (r A B : ℕ) :
    (steinerUnaryThinScaledRankHalted r A B).stk = fun port =>
      if port=6 then (B*r/A).bits.map some else if port=7 then thinScaleTallies A
      else if port=8 then thinScaleTallies B else [] := by
  funext port
  fin_cases port <;> rfl

/-- An arc-count bound on the rank and a common bound on the factors give a polynomial clock. -/
noncomputable def steinerUnaryThinScaledRankMachine_bounded (word : List Bool) (A B rankBound factorBound : ℕ)
    (rankFits : binaryWordValue word≤rankBound) (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    ThinScaleRun (steinerUnaryThinScaledRankStart word A B) (steinerUnaryThinScaledRankHalted (binaryWordValue word) A B)
      (4*word.length+12*(factorBound*rankBound)+8*rankBound+12*factorBound+32) := by
  let r := binaryWordValue word
  have product : B*r≤factorBound*rankBound := Nat.mul_le_mul numeratorFits rankFits
  have quotient : B*r/A≤B*r := Nat.div_le_self _ _
  have run := steinerUnaryThinScaledRankMachine_run word A B
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 4*word.length+8*(B*r)+8*r+4*B+8*A+4*(B*r/A)+32≤_
  change r≤rankBound at rankFits
  omega

end OnlineReachabilityPreservers
