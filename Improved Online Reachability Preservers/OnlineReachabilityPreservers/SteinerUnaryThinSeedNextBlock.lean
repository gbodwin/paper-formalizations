import OnlineReachabilityPreservers.SteinerFixedSeedWordsMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Extract one complete fixed-width bit row in its original order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinSeedNextPort := Fin 3
private abbrev ThinSeedNextSymbol := SteinerSeedWordsSymbol
private abbrev ThinSeedNextWord := List ThinSeedNextSymbol

private inductive ThinSeedNextLabel where
  | read | reverse
  deriving DecidableEq

private instance : Fintype ThinSeedNextLabel where
  elems := {.read,.reverse}
  complete label := by cases label <;> decide

private abbrev ThinSeedNextRegister := Option ThinSeedNextSymbol
private abbrev ThinSeedNextCode :=
  StackMachineTag.Program ThinSeedNextPort ThinSeedNextSymbol ThinSeedNextLabel ThinSeedNextRegister

private def thinSeedNextMark : ThinSeedNextSymbol := Sum.inr none
private def thinSeedNextBit (bit : Bool) : ThinSeedNextSymbol := Sum.inr (some bit)

private def thinSeedNextRead :
    StackPrefixMove ThinSeedNextPort ThinSeedNextSymbol ThinSeedNextLabel ThinSeedNextRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinSeedNextMark
  insert := []
  again := .read
  after := some .reverse
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinSeedNextReverse :
    StackPrefixMove ThinSeedNextPort ThinSeedNextSymbol ThinSeedNextLabel ThinSeedNextRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .reverse
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinSeedNextProgram : ThinSeedNextLabel → ThinSeedNextCode
  | .read => thinSeedNextRead.code
  | .reverse => thinSeedNextReverse.code

/-- Separate the first marked bit word from the remaining rows and suffix. -/
abbrev steinerUnaryThinSeedNextBlockMachine : FinTM2 where
  K := ThinSeedNextPort
  k₀ := 0
  k₁ := 2
  Γ _ := ThinSeedNextSymbol
  Λ := ThinSeedNextLabel
  σ := ThinSeedNextRegister
  main := .read
  initialState := none
  m := thinSeedNextProgram

private abbrev ThinSeedNextHost := steinerUnaryThinSeedNextBlockMachine
private abbrev ThinSeedNextRun (first last : ThinSeedNextHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedNextHost.step first (some last) time

private def thinSeedNextTapes (input work output : ThinSeedNextWord) : ThinSeedNextPort → ThinSeedNextWord :=
  ![input,work,output]

private def thinSeedNextCfg (phase : Option ThinSeedNextLabel) (input work output : ThinSeedNextWord) :
    ThinSeedNextHost.Cfg :=
  ⟨phase,none,thinSeedNextTapes input work output⟩

def steinerUnaryThinSeedNextBlockStart (bits : List Bool) (suffix : ThinSeedNextWord) : ThinSeedNextHost.Cfg :=
  thinSeedNextCfg (some ThinSeedNextHost.main) (bits.map thinSeedNextBit++thinSeedNextMark::suffix) [] []

def steinerUnaryThinSeedNextBlockHalted (bits : List Bool) (suffix : ThinSeedNextWord) : ThinSeedNextHost.Cfg :=
  thinSeedNextCfg none suffix [] (bits.map thinSeedNextBit)

/-- Return the same big-endian block on its own tape and consume only the first separator. -/
def steinerUnaryThinSeedNextBlockMachine_run (bits : List Bool) (suffix : ThinSeedNextWord) :
    ThinSeedNextRun (steinerUnaryThinSeedNextBlockStart bits suffix)
      (steinerUnaryThinSeedNextBlockHalted bits suffix) (2*bits.length+2) := by
  let word := bits.map thinSeedNextBit
  let input := thinSeedNextTapes (word++thinSeedNextMark::suffix) [] []
  have allowed (token : ThinSeedNextSymbol) (present : token∈word) :
      thinSeedNextRead.accept (some token)=true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
    cases bit <;> rfl
  have read := thinSeedNextRead.run (host := thinSeedNextProgram) rfl word (thinSeedNextMark::suffix)
    input rfl allowed rfl
  have middle : thinSeedNextRead.afterTapes word (thinSeedNextMark::suffix) input =
      thinSeedNextTapes suffix word.reverse [] := by
    change Function.update (Function.update input 1 (word.reverse++[])) 0 suffix=_
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [middle] at read
  have restored := thinSeedNextReverse.runAll (host := thinSeedNextProgram) rfl word.reverse
    (thinSeedNextTapes suffix word.reverse []) rfl rfl
  have final : thinSeedNextReverse.afterTapes word.reverse [] (thinSeedNextTapes suffix word.reverse []) =
      thinSeedNextTapes suffix [] word := by
    change Function.update (Function.update (thinSeedNextTapes suffix word.reverse []) 2 (word.reverse.reverse++[]))
      1 ([] : ThinSeedNextWord)=_
    rw [List.reverse_reverse,List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [final] at restored
  have all := EvalsToInTime.trans _ _ _ _ _ _ read restored
  have time : word.reverse.length+1+(word.length+1)=2*bits.length+2 := by
    simp only [word,List.length_reverse,List.length_map]
    omega
  rw [time] at all
  exact all

end OnlineReachabilityPreservers
