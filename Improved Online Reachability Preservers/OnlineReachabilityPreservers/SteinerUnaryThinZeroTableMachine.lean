import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Construct the dense initial zero-load tape from the number of cells and their bit width. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinZeroSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinZeroWord := List ThinZeroSymbol
private abbrev ThinZeroPorts := Fin 5
private instance : Fintype ThinZeroSymbol := steinerUnaryThinRoundedRowsMachine.Γk₀Fin
private instance : DecidableEq ThinZeroSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinZeroTally : ThinZeroSymbol := steinerGraphSeedWordSymbol (some true)
private def thinZeroBit : ThinZeroSymbol := steinerGraphSeedWordSymbol (some false)
private def thinZeroEnd : ThinZeroSymbol := steinerGraphSeedWordSymbol none
private def thinZeroTallies (amount : ℕ) : ThinZeroWord := List.replicate amount thinZeroTally
private def thinZeroCell (width : ℕ) : ThinZeroWord := List.replicate width thinZeroBit++[thinZeroEnd]

private inductive ThinZeroLabel where
  | prepare | next | copy | restore
  deriving DecidableEq

private instance : Fintype ThinZeroLabel where
  elems := {.prepare,.next,.copy,.restore}
  complete := by intro label; cases label <;> simp

private abbrev ThinZeroRegister := Option ThinZeroSymbol
private abbrev ThinZeroCode := StackMachineTag.Program ThinZeroPorts ThinZeroSymbol ThinZeroLabel ThinZeroRegister

private def thinZeroGoto (label : ThinZeroLabel) : ThinZeroCode := load (fun _ => none) (goto fun _ => label)

private def thinZeroCopy : StackWordCopy ThinZeroPorts ThinZeroSymbol ThinZeroLabel ThinZeroRegister where
  source := 1
  scratch := 2
  destination := 3
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .next
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinZeroProgram : ThinZeroLabel → ThinZeroCode
  | .prepare => pop 4 (fun _ => id) <|
    branch Option.isSome (push 1 (fun _ => thinZeroBit) (thinZeroGoto .prepare))
      (push 1 (fun _ => thinZeroEnd) (thinZeroGoto .next))
  | .next => pop 0 (fun _ => id) <|
    branch Option.isSome (thinZeroGoto .copy) (load (fun _ => none) halt)
  | .copy => thinZeroCopy.scanCode
  | .restore => thinZeroCopy.restorePart.code

/-- Build the zero word once and copy it once for each cell. -/
abbrev steinerUnaryThinZeroTableMachine : FinTM2 where
  K := ThinZeroPorts
  k₀ := 0
  k₁ := 3
  Γ _ := ThinZeroSymbol
  Λ := ThinZeroLabel
  σ := ThinZeroRegister
  main := .prepare
  initialState := none
  m := thinZeroProgram

private abbrev ThinZeroHost := steinerUnaryThinZeroTableMachine
private structure ThinZeroData where
  count : ThinZeroWord := []
  saved : ThinZeroWord := []
  output : ThinZeroWord := []
  width : ThinZeroWord := []
private def thinZeroTapes (f : ThinZeroData) : ThinZeroPorts → ThinZeroWord := ![f.count,f.saved,[],f.output,f.width]
private def thinZeroCfg (label : Option ThinZeroLabel) (f : ThinZeroData) : ThinZeroHost.Cfg := ⟨label,none,thinZeroTapes f⟩
private abbrev ThinZeroRun (first last : ThinZeroHost.Cfg) (time : ℕ) := EvalsToInTime ThinZeroHost.step first (some last) time

private def thinZeroThen {first middle last : ThinZeroHost.Cfg} {x y : ℕ}
    (before : ThinZeroRun first middle x) (after : ThinZeroRun middle last y) : ThinZeroRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinZeroSetCount (f : ThinZeroData) (word : ThinZeroWord) :
    Function.update (thinZeroTapes f) 0 word=thinZeroTapes {f with count := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinZeroSetSaved (f : ThinZeroData) (word : ThinZeroWord) :
    Function.update (thinZeroTapes f) 1 word=thinZeroTapes {f with saved := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinZeroSetOutput (f : ThinZeroData) (word : ThinZeroWord) :
    Function.update (thinZeroTapes f) 3 word=thinZeroTapes {f with output := word} := by
  funext i; fin_cases i <;> rfl
private theorem thinZeroSetWidth (f : ThinZeroData) (word : ThinZeroWord) :
    Function.update (thinZeroTapes f) 4 word=thinZeroTapes {f with width := word} := by
  funext i; fin_cases i <;> rfl

/-- Start with two unary counters and an arbitrary continuation on the output tape. -/
def steinerUnaryThinZeroTableStart (count width : ℕ) (suffix : ThinZeroWord) : ThinZeroHost.Cfg :=
  thinZeroCfg (some .prepare) {count := thinZeroTallies count,width := thinZeroTallies width,output := suffix}

/-- Keep the fixed zero word and return the full table before the continuation. -/
def steinerUnaryThinZeroTableHalted (width : ℕ) (output : ThinZeroWord) : ThinZeroHost.Cfg :=
  thinZeroCfg none {saved := (thinZeroCell width).reverse,output}

private def thinZeroPrepare (width : ℕ) (count saved output : ThinZeroWord) :
    ThinZeroRun (thinZeroCfg (some .prepare) {count,saved,output,width := thinZeroTallies width})
      (thinZeroCfg (some .next) {count,saved := (thinZeroCell width).reverse++saved,output}) (width+1) := by
  induction width generalizing saved with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let start : ThinZeroData := {count,saved,output}
    change some (⟨some .next,none,Function.update (Function.update (thinZeroTapes start) 4 []) 1
      (thinZeroEnd::saved)⟩ : ThinZeroHost.Cfg)=_
    rw [thinZeroSetWidth,thinZeroSetSaved]
    rfl
  | succ width ih =>
    let start : ThinZeroData := {count,saved,output,width := thinZeroTally::thinZeroTallies width}
    have one : ThinZeroRun (thinZeroCfg (some .prepare) start)
        (thinZeroCfg (some .prepare) {count,saved := thinZeroBit::saved,output,width := thinZeroTallies width}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .prepare,none,Function.update (Function.update (thinZeroTapes start) 4 (thinZeroTallies width))
        1 (thinZeroBit::saved)⟩ : ThinZeroHost.Cfg)=_
      rw [thinZeroSetWidth,thinZeroSetSaved]
      rfl
    have rest := ih (thinZeroBit::saved)
    have shape : (thinZeroCell width.succ).reverse++saved=(thinZeroCell width).reverse++thinZeroBit::saved := by
      simp only [thinZeroCell,Nat.succ_eq_add_one,List.replicate_succ,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.cons_append,List.nil_append]
    rw [shape]
    simpa only [start,thinZeroTallies,Nat.succ_eq_add_one,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      thinZeroThen one rest

private def thinZeroFill (count : ℕ) (word output : ThinZeroWord) :
    ThinZeroRun (thinZeroCfg (some .next) {count := thinZeroTallies count,saved := word,output})
      (thinZeroCfg none {saved := word,output := (List.replicate count word.reverse).flatten++output})
      (count*(2*word.length+3)+1) := by
  induction count generalizing output with
  | zero =>
    refine ⟨⟨1,?_⟩,by simp⟩
    let start : ThinZeroData := {saved := word,output}
    change some (⟨none,none,Function.update (thinZeroTapes start) 0 []⟩ : ThinZeroHost.Cfg)=_
    rw [thinZeroSetCount]
    rfl
  | succ count ih =>
    let start : ThinZeroData := {count := thinZeroTally::thinZeroTallies count,saved := word,output}
    let copy : ThinZeroData := {count := thinZeroTallies count,saved := word,output}
    have gate : ThinZeroRun (thinZeroCfg (some .next) start) (thinZeroCfg (some .copy) copy) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .copy,none,Function.update (thinZeroTapes start) 0 (thinZeroTallies count)⟩ : ThinZeroHost.Cfg)=_
      rw [thinZeroSetCount]
      rfl
    have dup := thinZeroCopy.run (host := thinZeroProgram) rfl rfl word (thinZeroTapes copy) rfl rfl
    change ThinZeroRun (thinZeroCfg (some .copy) copy)
      ⟨some .next,none,Function.update (thinZeroTapes copy) 3 (word.reverse++output)⟩ (2*word.length+2) at dup
    rw [thinZeroSetOutput] at dup
    have all := thinZeroThen (thinZeroThen gate dup) (ih (word.reverse++output))
    have allRows : (List.replicate count.succ word.reverse).flatten++output =
        (List.replicate count word.reverse).flatten++(word.reverse++output) := by
      rw [Nat.succ_eq_add_one,List.replicate_succ',List.flatten_append]
      simp [List.append_assoc]
    rw [allRows]
    have clock : 1+(2*word.length+2)+(count*(2*word.length+3)+1)=count.succ*(2*word.length+3)+1 := by
      rw [Nat.succ_mul count (2*word.length+3)]
      omega
    rw [← clock]
    simpa only [start,thinZeroTallies,List.replicate_succ,Nat.succ_eq_add_one] using all

/-- The initial table has one separately terminated all-zero word per supplied cell. -/
def steinerUnaryThinZeroTableAnswer (count width : ℕ) : ThinZeroWord :=
  (encodeSteinerUnaryBitCells (List.replicate count (List.replicate width false))).map steinerGraphSeedWordSymbol

private theorem thinZeroAnswer_cells (count width : ℕ) :
    steinerUnaryThinZeroTableAnswer count width=(List.replicate count (thinZeroCell width)).flatten := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change (encodeSteinerUnaryBitCells (List.replicate count.succ (List.replicate width false))).map _ = _
    simp only [List.replicate_succ,encodeSteinerUnaryBitCells,List.flatMap_cons,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,List.flatten_cons,thinZeroCell,thinZeroBit,thinZeroEnd]
    exact congrArg (fun tail => thinZeroCell width++tail) ih

/-- The transition bound counts the width scan and every copied output symbol. -/
def steinerUnaryThinZeroTableMachine_run (count width : ℕ) (suffix : ThinZeroWord) :
    ThinZeroRun (steinerUnaryThinZeroTableStart count width suffix)
      (steinerUnaryThinZeroTableHalted width (steinerUnaryThinZeroTableAnswer count width++suffix))
      (width+1+(count*(2*(width+1)+3)+1)) := by
  have prepare := thinZeroPrepare width (thinZeroTallies count) [] suffix
  rw [List.append_nil] at prepare
  have fill := thinZeroFill count (thinZeroCell width).reverse suffix
  rw [List.reverse_reverse,List.length_reverse,← thinZeroAnswer_cells] at fill
  have length : (thinZeroCell width).length=width+1 := by simp [thinZeroCell]
  rw [length] at fill
  exact thinZeroThen prepare fill

theorem steinerUnaryThinZeroTableStart_stk (count width : ℕ) (suffix : ThinZeroWord) :
    (steinerUnaryThinZeroTableStart count width suffix).stk = ![thinZeroTallies count,[],[],suffix,thinZeroTallies width] := rfl

theorem steinerUnaryThinZeroTableHalted_output (width : ℕ) (output : ThinZeroWord) :
    (steinerUnaryThinZeroTableHalted width output).stk 3 = output := rfl

end OnlineReachabilityPreservers
