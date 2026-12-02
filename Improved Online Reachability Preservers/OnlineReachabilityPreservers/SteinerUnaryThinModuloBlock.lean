import OnlineReachabilityPreservers.SteinerBinaryToUnaryMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerThinModuloSampling
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryDivModMachine

/-! Decode a fixed big-endian fair-bit block into a binary residue. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinModToUnary := steinerBinaryToUnaryMachine
private abbrev ThinModDivide := steinerUnaryDivModMachine
private abbrev ThinModToBinary := steinerUnaryBinaryWordMachine
private abbrev ThinModPorts := Fin 16
private abbrev ThinModSymbol := Option Bool
private abbrev ThinModWord := List ThinModSymbol
private abbrev ThinModTapes := ThinModPorts → ThinModWord

private instance : Fintype ThinModToUnary.Λ := ThinModToUnary.ΛFin
private instance : Fintype ThinModDivide.Λ := ThinModDivide.ΛFin
private instance : Fintype ThinModToBinary.Λ := ThinModToBinary.ΛFin
private instance : Fintype ThinModDivide.σ := ThinModDivide.σFin

private inductive ThinModLabel where
  | value (phase : ThinModToUnary.Λ)
  | delimiter | copy | restore
  | divide (phase : ThinModDivide.Λ)
  | quotient
  | binary (phase : ThinModToBinary.Λ)
  | finish
  deriving Fintype

private abbrev ThinModRegister := Option ThinModSymbol × ThinModDivide.σ
private abbrev ThinModCode := StackMachineTag.Program ThinModPorts ThinModSymbol ThinModLabel ThinModRegister

private def thinModInitial : ThinModRegister := (none,ThinModDivide.initialState)
private def thinModSave (token : Option ThinModSymbol) : ThinModRegister := (token,ThinModDivide.initialState)
private def thinModValueSlots : Fin 4 ↪ ThinModPorts := ⟨![11,12,6,13],by decide⟩
private def thinModDivideSlots : Fin 11 ↪ ThinModPorts := Fin.castAddEmb 5
private def thinModBinarySlots : Fin 4 ↪ ThinModPorts := ⟨![10,11,12,15],by decide⟩
private def thinModValueEntry : ThinModLabel :=
  .value ((steinerBinaryToUnaryPrepared []).l.getD ThinModToUnary.main)
private def thinModDivideEntry : ThinModLabel := .divide ThinModDivide.main
private def thinModBinaryEntry : ThinModLabel := .binary ThinModToBinary.main

private def thinModBitTag {L : Type} (label : L → ThinModLabel) :
    StackMachineTag Bool ThinModSymbol L ThinModLabel (Option Bool) ThinModRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister := fun token => thinModSave (token.map some)
  readRegister := fun state => state.1.bind id
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register token := by cases token <;> rfl

private def thinModDivideTag :
    StackMachineTag ThinModSymbol ThinModSymbol ThinModDivide.Λ ThinModLabel ThinModDivide.σ ThinModRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (none,state)
  readRegister := Prod.snd
  writeLabel := .divide
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinModCopy :
    StackWordCopy ThinModPorts ThinModSymbol ThinModLabel ThinModRegister where
  source := 14
  scratch := 11
  destination := 6
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some thinModDivideEntry
  initial := thinModInitial
  record := thinModSave
  read := Prod.fst
  read_record _ := rfl

private def thinModQuotient :
    StackPrefixMove ThinModPorts ThinModSymbol ThinModLabel ThinModRegister where
  source := 10
  destination := 13
  apart := by decide
  delimiter := some none
  insert := []
  again := .quotient
  after := some thinModBinaryEntry
  initial := thinModInitial
  record := thinModSave
  read := Prod.fst
  read_record _ := rfl

private def thinModProgram : ThinModLabel → ThinModCode
  | .value state => StackIndexEmbedding.statement thinModValueSlots
      ((thinModBitTag .value).returningStatement .delimiter (ThinModToUnary.m state))
  | .delimiter => push 6 (fun _ => none) (goto fun _ => .copy)
  | .copy => thinModCopy.scanCode
  | .restore => thinModCopy.restorePart.code
  | .divide state => StackIndexEmbedding.statement thinModDivideSlots
      (thinModDivideTag.returningStatement .quotient (ThinModDivide.m state))
  | .quotient => thinModQuotient.code
  | .binary state => StackIndexEmbedding.statement thinModBinarySlots
      ((thinModBitTag .binary).returningStatement .finish (ThinModToBinary.m state))
  | .finish => halt

/-- Read the supplied block as big endian and write the canonical low-first residue. -/
abbrev steinerUnaryThinModuloBlockMachine : FinTM2 where
  K := ThinModPorts
  k₀ := 12
  k₁ := 15
  Γ _ := ThinModSymbol
  Λ := ThinModLabel
  σ := ThinModRegister
  main := thinModValueEntry
  initialState := thinModInitial
  m := thinModProgram

private abbrev ThinModHost := steinerUnaryThinModuloBlockMachine
private abbrev ThinModRun (first last : ThinModHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinModHost.step first (some last) time

private def thinModTallies (m : ℕ) : ThinModWord := List.replicate m (some true)

private def thinModChart (digit : List Bool) (packed answer quotient : ThinModWord) (m : ℕ)
    (binary : List Bool) : ThinModTapes := fun port =>
  if port=6 then packed
  else if port=10 then answer
  else if port=12 then digit.map some
  else if port=13 then quotient
  else if port=14 then thinModTallies m
  else if port=15 then binary.map some
  else []

private def thinModCfg (phase : Option ThinModLabel) (digit : List Bool) (packed answer quotient : ThinModWord) (m : ℕ)
    (binary : List Bool) : ThinModHost.Cfg :=
  ⟨phase,thinModInitial,thinModChart digit packed answer quotient m binary⟩

def steinerUnaryThinModuloBlockStart (word : List Bool) (m : ℕ) : ThinModHost.Cfg :=
  thinModCfg (some ThinModHost.main) word [] [] [] m []

/-- The quotient and the restored divisor are retained on separate tapes. -/
def steinerUnaryThinModuloBlockHalted (value m : ℕ) : ThinModHost.Cfg :=
  thinModCfg none [] [] [] (thinModTallies (value/m)) m (value%m).bits

private theorem thinModMounted {k : ℕ} (slots : Fin k ↪ ThinModPorts) (child : Fin k → ThinModWord)
    (base chart : ThinModTapes) (active : ∀ i, chart (slots i)=child i)
    (outside : ∀ i, (∀ j, slots j≠i) → chart i=base i) :
    StackIndexEmbedding.tapesAt slots child base=chart := by
  funext i
  by_cases mounted : ∃ j, slots j=i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,active]
  · have off (j : Fin k) : slots j≠i := fun eq => mounted ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off,outside i off]

private theorem thinModValueMount (word : List Bool) (value : ThinModWord) (m : ℕ) :
    StackIndexEmbedding.tapesAt thinModValueSlots ![[],word.map some,value,[]] (thinModChart [] [] [] [] m []) =
      thinModChart word value [] [] m [] := by
  apply thinModMounted
  · intro i
    fin_cases i <;> rfl
  · intro i off
    have noWord : i≠12 := fun h => off 1 (by rw [h]; rfl)
    have noValue : i≠6 := fun h => off 2 (by rw [h]; rfl)
    simp only [thinModChart,noWord,noValue,ite_false]

private theorem thinModDivideMount (packed answer : ThinModWord) (m : ℕ) :
    StackIndexEmbedding.tapesAt thinModDivideSlots ![[],[],[],[],[],[],packed,[],[],[],answer]
      (thinModChart [] [] [] [] m []) = thinModChart [] packed answer [] m [] := by
  apply thinModMounted
  · intro i
    fin_cases i <;> rfl
  · intro i off
    have noPacked : i≠6 := fun h => off 6 (by rw [h]; rfl)
    have noAnswer : i≠10 := fun h => off 10 (by rw [h]; rfl)
    simp only [thinModChart,noPacked,noAnswer,ite_false]

private theorem thinModBinaryMount (residue quotient : ThinModWord) (m : ℕ) (bits : List Bool) :
    StackIndexEmbedding.tapesAt thinModBinarySlots ![residue,[],[],bits.map some] (thinModChart [] [] [] quotient m []) =
      thinModChart [] [] residue quotient m bits := by
  apply thinModMounted
  · intro i
    fin_cases i <;> rfl
  · intro i off
    have noResidue : i≠10 := fun h => off 0 (by rw [h]; rfl)
    have noBinary : i≠15 := fun h => off 3 (by rw [h]; rfl)
    simp only [thinModChart,noResidue,noBinary,ite_false]

private def thinModThen {first middle last : ThinModHost.Cfg} {x y : ℕ}
    (before : ThinModRun first middle x) (after : ThinModRun middle last y) : ThinModRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinModReadValue (word : List Bool) (m : ℕ) :
    let value := binaryWordValue word.reverse
    ThinModRun (steinerUnaryThinModuloBlockStart word m)
      (thinModCfg (some .delimiter) [] (thinModTallies value) [] [] m [])
      (3*word.length+3*value+1) := by
  intro value
  have run := steinerBinaryToUnaryMachine_finishPrepared word.reverse
  have lifted := StackIndexEmbedding.mountedReturn_run thinModValueSlots (thinModBitTag .value) .delimiter
    (thinModChart [] [] [] [] m []) (base := ThinModToUnary.m) (host := thinModProgram) (fun _ => rfl) run
  change ThinModRun
    ⟨some thinModValueEntry,thinModInitial,StackIndexEmbedding.tapesAt thinModValueSlots
      (fun i => ((steinerBinaryToUnaryPrepared word.reverse).stk i).map some) (thinModChart [] [] [] [] m [])⟩
    ⟨some .delimiter,thinModInitial,StackIndexEmbedding.tapesAt thinModValueSlots
      (fun i => ((haltList ThinModToUnary (encodeSteinerUnaryProductCount value)).stk i).map some)
      (thinModChart [] [] [] [] m [])⟩ (3*word.reverse.length+3*value+1) at lifted
  have input : (fun i : Fin 4 => ((steinerBinaryToUnaryPrepared word.reverse).stk i).map some) =
      ![[],word.map some,[],[]] := by
    funext i
    fin_cases i
    · rfl
    · change word.reverse.reverse.map some=word.map some
      rw [List.reverse_reverse]
    · rfl
    · rfl
  have output : (fun i : Fin 4 => ((haltList ThinModToUnary (encodeSteinerUnaryProductCount value)).stk i).map some) =
      ![[],[],thinModTallies value,[]] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change (List.replicate value true).map some=thinModTallies value
      simp only [thinModTallies,List.map_replicate]
    · rfl
  have first := thinModValueMount word [] m
  have last := thinModValueMount [] (thinModTallies value) m
  change StackIndexEmbedding.tapesAt thinModValueSlots ![[],[],thinModTallies value,[]] _ = _ at last
  rw [input,output,first,last,List.length_reverse] at lifted
  exact lifted

private theorem thinModSetPacked (before after : ThinModWord) (m : ℕ) :
    Function.update (thinModChart [] before [] [] m []) 6 after=thinModChart [] after [] [] m [] := by
  funext i
  by_cases same : i=6
  · subst i
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne same]
    simp only [thinModChart,same,ite_false]

private def thinModSetDelimiter (value m : ℕ) :
    ThinModRun (thinModCfg (some .delimiter) [] (thinModTallies value) [] [] m [])
      (thinModCfg (some .copy) [] (none::thinModTallies value) [] [] m []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some ⟨some ThinModLabel.copy,thinModInitial,
      Function.update (thinModChart [] (thinModTallies value) [] [] m []) 6 (none::thinModTallies value)⟩ : Option ThinModHost.Cfg)=_
  rw [thinModSetPacked]
  rfl

private def thinModPackOperands (value m : ℕ) :
    ThinModRun (thinModCfg (some .copy) [] (none::thinModTallies value) [] [] m [])
      (thinModCfg (some thinModDivideEntry) [] (encodeSteinerUnaryDivMod (value,m)) [] [] m []) (2*m+2) := by
  let start := thinModChart [] (none::thinModTallies value) [] [] m []
  have copied := thinModCopy.run (host := thinModProgram) rfl rfl (thinModTallies m) start rfl rfl
  change ThinModRun _ ⟨some thinModDivideEntry,thinModInitial,
    Function.update (thinModChart [] (none::thinModTallies value) [] [] m []) 6
      ((thinModTallies m).reverse++none::thinModTallies value)⟩ (2*(thinModTallies m).length+2) at copied
  have packed : (thinModTallies m).reverse++none::thinModTallies value=encodeSteinerUnaryDivMod (value,m) := by
    simp only [thinModTallies,List.reverse_replicate]
    rfl
  have length : (thinModTallies m).length=m := List.length_replicate
  rw [thinModSetPacked,packed,length] at copied
  exact copied

private noncomputable def thinModComputeDivision (value m : ℕ) :
    ThinModRun (thinModCfg (some thinModDivideEntry) [] (encodeSteinerUnaryDivMod (value,m)) [] [] m [])
      (thinModCfg (some .quotient) [] [] (steinerUnaryDivModAnswer (value,m)) [] m []) (16*(m+value+1)+12) := by
  let input := encodeSteinerUnaryDivMod (value,m)
  let output := steinerUnaryDivModAnswer (value,m)
  have run := steinerUnaryDivModMachine_run (value,m)
  change EvalsToInTime ThinModDivide.step (initList ThinModDivide input) (some (haltList ThinModDivide output))
    (16*input.length+12) at run
  have lifted := StackIndexEmbedding.mountedReturn_run thinModDivideSlots thinModDivideTag .quotient
    (thinModChart [] [] [] [] m []) (base := ThinModDivide.m) (host := thinModProgram) (fun _ => rfl) run
  change ThinModRun
    ⟨some thinModDivideEntry,thinModInitial,StackIndexEmbedding.tapesAt thinModDivideSlots
      (fun i => ((initList ThinModDivide input).stk i).map id) (thinModChart [] [] [] [] m [])⟩
    ⟨some .quotient,thinModInitial,StackIndexEmbedding.tapesAt thinModDivideSlots
      (fun i => ((haltList ThinModDivide output).stk i).map id) (thinModChart [] [] [] [] m [])⟩ _ at lifted
  have first : (initList ThinModDivide input).stk=![[],[],[],[],[],[],input,[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  have last : (haltList ThinModDivide output).stk=![[],[],[],[],[],[],[],[],[],[],output] := by
    funext i
    fin_cases i <;> rfl
  simp only [List.map_id,first,last,thinModDivideMount] at lifted
  have length : input.length=m+value+1 := by
    change (thinModTallies m++none::thinModTallies value).length=_
    simp only [thinModTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  rw [length] at lifted
  exact lifted

private def thinModSeparateQuotient (value m : ℕ) :
    ThinModRun (thinModCfg (some .quotient) [] [] (steinerUnaryDivModAnswer (value,m)) [] m [])
      (thinModCfg (some thinModBinaryEntry) [] [] (thinModTallies (value%m)) (thinModTallies (value/m)) m [])
      (value/m+1) := by
  let begin := thinModChart [] [] (steinerUnaryDivModAnswer (value,m)) [] m []
  have moved := thinModQuotient.runUnary (host := thinModProgram) rfl (some true) (value/m)
    (none::thinModTallies (value%m)) begin rfl rfl rfl
  change ThinModRun _ ⟨some thinModBinaryEntry,thinModInitial,
    thinModQuotient.afterTapes (thinModTallies (value/m)) (none::thinModTallies (value%m)) begin⟩ _ at moved
  have exactChart : thinModQuotient.afterTapes (thinModTallies (value/m)) (none::thinModTallies (value%m)) begin=
      thinModChart [] [] (thinModTallies (value%m)) (thinModTallies (value/m)) m [] := by
    change Function.update (Function.update begin 13 ((thinModTallies (value/m)).reverse++[]))
      10 (thinModTallies (value%m))=_
    simp only [thinModTallies,List.reverse_replicate,List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [exactChart] at moved
  exact moved

private noncomputable def thinModWriteBinary (value m : ℕ) :
    ThinModRun (thinModCfg (some thinModBinaryEntry) [] [] (thinModTallies (value%m)) (thinModTallies (value/m)) m [])
      (thinModCfg (some .finish) [] [] [] (thinModTallies (value/m)) m (value%m).bits) (4*(value%m)+2) := by
  let remainder := value%m
  let quotient := thinModTallies (value/m)
  let input := encodeSteinerUnaryProductCount remainder
  let base := thinModChart [] [] [] quotient m []
  have run := steinerUnaryBinaryWordMachine_run remainder
  change EvalsToInTime ThinModToBinary.step (initList ThinModToBinary input)
    (some (haltList ThinModToBinary remainder.bits)) (4*remainder+2) at run
  have lifted := StackIndexEmbedding.mountedReturn_run thinModBinarySlots (thinModBitTag .binary) .finish
    base (base := ThinModToBinary.m) (host := thinModProgram) (fun _ => rfl) run
  change ThinModRun
    ⟨some thinModBinaryEntry,thinModInitial,StackIndexEmbedding.tapesAt thinModBinarySlots
      (fun i => ((initList ThinModToBinary input).stk i).map some) base⟩
    ⟨some .finish,thinModInitial,StackIndexEmbedding.tapesAt thinModBinarySlots
      (fun i => ((haltList ThinModToBinary remainder.bits).stk i).map some) base⟩ _ at lifted
  have first : (fun i : Fin 4 => ((initList ThinModToBinary input).stk i).map some)=![thinModTallies remainder,[],[],[]] := by
    funext i
    fin_cases i
    · change (List.replicate remainder true).map some=thinModTallies remainder
      simp only [thinModTallies,List.map_replicate]
    · rfl
    · rfl
    · rfl
  have last : (fun i : Fin 4 => ((haltList ThinModToBinary remainder.bits).stk i).map some)=![[],[],[],remainder.bits.map some] := by
    funext i
    fin_cases i <;> rfl
  rw [first,last] at lifted
  change ThinModRun ⟨some thinModBinaryEntry,thinModInitial,StackIndexEmbedding.tapesAt thinModBinarySlots _ (thinModChart [] [] [] quotient m [])⟩
    ⟨some .finish,thinModInitial,StackIndexEmbedding.tapesAt thinModBinarySlots _ (thinModChart [] [] [] quotient m [])⟩ _ at lifted
  have blank := thinModBinaryMount (thinModTallies remainder) quotient m []
  change StackIndexEmbedding.tapesAt thinModBinarySlots ![thinModTallies remainder,[],[],[]] _ = _ at blank
  rw [blank,thinModBinaryMount] at lifted
  exact lifted

/-- Decode an arbitrary complete supplied word and retain the exact quotient and divisor. -/
noncomputable def steinerUnaryThinModuloBlockMachine_run (word : List Bool) (m : ℕ) :
    let value := binaryWordValue word.reverse
    ThinModRun (steinerUnaryThinModuloBlockStart word m) (steinerUnaryThinModuloBlockHalted value m)
      (3*word.length+19*value+18*m+value/m+4*(value%m)+36) := by
  intro value
  have compute := thinModReadValue word m
  have stop : ThinModRun (thinModCfg (some .finish) [] [] [] (thinModTallies (value/m)) m (value%m).bits)
      (steinerUnaryThinModuloBlockHalted value m) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinModThen (thinModThen (thinModThen (thinModThen (thinModThen (thinModThen compute
    (thinModSetDelimiter value m)) (thinModPackOperands value m)) (thinModComputeDivision value m))
    (thinModSeparateQuotient value m)) (thinModWriteBinary value m)) stop
  change ThinModRun _ _
    ((3*word.length+3*value+1)+1+(2*m+2)+(16*(m+value+1)+12)+(value/m+1)+(4*(value%m)+2)+1) at run
  have clock : (3*word.length+3*value+1)+1+(2*m+2)+(16*(m+value+1)+12)+(value/m+1)+(4*(value%m)+2)+1=
      3*word.length+19*value+18*m+value/m+4*(value%m)+36 := by omega
  rw [clock] at run
  exact run

/-- At the fair-bit sampling width the actual residue run has a polynomial clock in the arc count. -/
noncomputable def steinerUnaryThinModuloBlockMachine_fair (word : List Bool) (m : ℕ)
    (hasArcs : 0<m) (width : word.length=thinModuloWidth m) :
    ThinModRun (steinerUnaryThinModuloBlockStart word m)
      (steinerUnaryThinModuloBlockHalted (binaryWordValue word.reverse) m)
      (80*m^2+22*m+3*thinModuloWidth m+36) := by
  let value := binaryWordValue word.reverse
  have vLt : value<4*m^2 := by
    have size := binaryWordValue_lt_pow word.reverse
    rw [List.length_reverse,width] at size
    exact size.trans_le (thinModuloWidth_supply hasArcs).2
  have qLe : value/m≤value := Nat.div_le_self _ _
  have rLt : value%m<m := Nat.mod_lt _ hasArcs
  have run := steinerUnaryThinModuloBlockMachine_run word m
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 3*word.length+19*value+18*m+value/m+4*(value%m)+36≤_
  rw [width]
  omega

/-- Preparing a block changes only its bit-input tape. -/
theorem steinerUnaryThinModuloBlockStart_tapes (word : List Bool) (m : ℕ) :
    (steinerUnaryThinModuloBlockStart word m).stk =
      Function.update (steinerUnaryThinModuloBlockStart [] m).stk 12 (word.map some) := by
  funext slot
  by_cases input : slot=12
  · subst slot
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne input]
    simp only [steinerUnaryThinModuloBlockStart,thinModCfg,thinModChart,input,ite_false]

/-- The returned frame differs from a fresh frame only on the two result tapes. -/
theorem steinerUnaryThinModuloBlockHalted_tapes (value m : ℕ) :
    (steinerUnaryThinModuloBlockHalted value m).stk =
      Function.update (Function.update (steinerUnaryThinModuloBlockStart [] m).stk 13
        (List.replicate (value/m) (some true))) 15 ((value%m).bits.map some) := by
  funext slot
  by_cases quotient : slot=13
  · subst slot
    rw [Function.update_of_ne (by decide : (13 : Fin 16)≠15),Function.update_self]
    rfl
  by_cases bits : slot=15
  · subst slot
    rw [Function.update_self]
    rfl
  rw [Function.update_of_ne bits,Function.update_of_ne quotient]
  simp only [steinerUnaryThinModuloBlockStart,steinerUnaryThinModuloBlockHalted,thinModCfg,
    thinModChart,quotient,bits,ite_false]

end OnlineReachabilityPreservers
