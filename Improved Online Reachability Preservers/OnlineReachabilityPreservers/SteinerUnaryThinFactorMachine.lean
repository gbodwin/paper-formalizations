import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Form the exact Section 5 rounding factor from the thickness threshold and the original dimension. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinFactorSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinFactorWord := List ThinFactorSymbol
private abbrev ThinFactorConvert := steinerUnaryBinaryWordMachine
private abbrev ThinFactorPorts := Fin 5
private instance : Fintype ThinFactorSymbol := steinerUnaryThinRoundedRowsMachine.Γk₀Fin
private instance : Fintype ThinFactorConvert.Λ := ThinFactorConvert.ΛFin
private instance : Fintype ThinFactorConvert.σ := ThinFactorConvert.σFin
private def thinFactorBit (b : Bool) : ThinFactorSymbol := steinerGraphSeedWordSymbol (some b)
private def thinFactorTally := thinFactorBit true
private def thinFactorUnary (n : ℕ) : ThinFactorWord := List.replicate n thinFactorTally

private inductive ThinFactorLabel where
  | count (seen : Bool) | binary (state : ThinFactorConvert.Λ) | finish
  deriving Fintype

private abbrev ThinFactorRegister := Option ThinFactorSymbol × ThinFactorConvert.σ
private abbrev ThinFactorCode := StackMachineTag.Program ThinFactorPorts ThinFactorSymbol ThinFactorLabel ThinFactorRegister
private def thinFactorInitial : ThinFactorRegister := (none,ThinFactorConvert.initialState)
private def thinFactorEntry : ThinFactorLabel := .binary ThinFactorConvert.main
private def thinFactorNext (label : ThinFactorLabel) : ThinFactorCode := load (fun _ => thinFactorInitial) (goto fun _ => label)
private def thinFactorFour (next : ThinFactorCode) : ThinFactorCode :=
  push 0 (fun _ => thinFactorTally) (push 0 (fun _ => thinFactorTally)
    (push 0 (fun _ => thinFactorTally) (push 0 (fun _ => thinFactorTally) next)))

private def thinFactorTag : StackMachineTag Bool ThinFactorSymbol ThinFactorConvert.Λ ThinFactorLabel
    ThinFactorConvert.σ ThinFactorRegister where
  writeSymbol := thinFactorBit
  readSymbol
    | .inr (.inr (.inr (some b))) => some b
    | _ => none
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .binary
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFactorSlots : Fin 4 ↪ ThinFactorPorts := Fin.castAddEmb 1

private def thinFactorProgram : ThinFactorLabel → ThinFactorCode
  | .count seen => pop 4 (fun _ bit => (bit,ThinFactorConvert.initialState)) <|
    branch (fun register => register.1.isSome)
      (thinFactorFour (thinFactorNext (.count true)))
      (if seen then thinFactorNext thinFactorEntry else thinFactorFour (thinFactorNext thinFactorEntry))
  | .binary state => StackIndexEmbedding.statement thinFactorSlots
    (thinFactorTag.returningStatement .finish (ThinFactorConvert.m state))
  | .finish => load (fun _ => thinFactorInitial) halt

/-- Count four added units per dimension bit, then run the exact binary conversion. -/
abbrev steinerUnaryThinFactorMachine : FinTM2 where
  K := ThinFactorPorts
  k₀ := 0
  k₁ := 3
  Γ _ := ThinFactorSymbol
  Λ := ThinFactorLabel
  σ := ThinFactorRegister
  main := .count false
  initialState := thinFactorInitial
  m := thinFactorProgram

private abbrev ThinFactorHost := steinerUnaryThinFactorMachine
private def thinFactorTapes (units answer bits : ThinFactorWord) : ThinFactorPorts → ThinFactorWord := ![units,[],[],answer,bits]
private def thinFactorCfg (label : Option ThinFactorLabel) (units answer bits : ThinFactorWord) : ThinFactorHost.Cfg :=
  ⟨label,thinFactorInitial,thinFactorTapes units answer bits⟩
private abbrev ThinFactorRun (first last : ThinFactorHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinFactorHost.step first (some last) ticks

private def thinFactorThen {first middle last : ThinFactorHost.Cfg} {x y : ℕ}
    (before : ThinFactorRun first middle x) (after : ThinFactorRun middle last y) : ThinFactorRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinFactorSetUnits (units answer bits next : ThinFactorWord) :
    Function.update (thinFactorTapes units answer bits) 0 next=thinFactorTapes next answer bits := by
  funext i; fin_cases i <;> rfl
private theorem thinFactorSetAnswer (units answer bits next : ThinFactorWord) :
    Function.update (thinFactorTapes units answer bits) 3 next=thinFactorTapes units next bits := by
  funext i; fin_cases i <;> rfl
private theorem thinFactorSetBits (units answer bits next : ThinFactorWord) :
    Function.update (thinFactorTapes units answer bits) 4 next=thinFactorTapes units answer next := by
  funext i; fin_cases i <;> rfl

/-- Supply the unary thickness threshold and the actual low-first dimension bits. -/
def steinerUnaryThinFactorStart (threshold : ℕ) (bits : List Bool) : ThinFactorHost.Cfg :=
  thinFactorCfg (some (.count false)) (thinFactorUnary threshold) [] (bits.map thinFactorBit)

/-- The only live field at return is the binary rounding factor. -/
def steinerUnaryThinFactorHalted (factor : ℕ) : ThinFactorHost.Cfg :=
  thinFactorCfg none [] (factor.bits.map thinFactorBit) []

private def thinFactorWidth (seen : Bool) (bits : List Bool) : ℕ := if seen then bits.length else max 1 bits.length

private theorem thinFactorUnaryFour (value : ℕ) : thinFactorUnary (value+4) =
    thinFactorTally::thinFactorTally::thinFactorTally::thinFactorTally::thinFactorUnary value := rfl

private def thinFactorCount (seen : Bool) (bits : List Bool) (threshold : ℕ) :
    ThinFactorRun (thinFactorCfg (some (.count seen)) (thinFactorUnary threshold) [] (bits.map thinFactorBit))
      (thinFactorCfg (some thinFactorEntry) (thinFactorUnary (threshold+4*thinFactorWidth seen bits)) [] [])
      (bits.length+1) := by
  induction bits generalizing seen threshold with
  | nil =>
    cases seen
    · refine ⟨⟨1,?_⟩,le_rfl⟩
      let bank := thinFactorTapes (thinFactorUnary threshold) [] []
      have empty : bank 4=[] := rfl
      have units : bank 0=thinFactorUnary threshold := rfl
      change some (TM2.stepAux (thinFactorProgram (.count false)) thinFactorInitial bank)=_
      simp only [thinFactorProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,
        Bool.false_eq_true,ite_false,thinFactorFour,thinFactorNext,Function.update_self,Function.update_idem,
        Function.update_of_ne (by decide : (0 : ThinFactorPorts)≠4),units,← thinFactorUnaryFour]
      change some (⟨some thinFactorEntry,thinFactorInitial,
        Function.update (Function.update (thinFactorTapes (thinFactorUnary threshold) [] []) 4 []) 0
          (thinFactorUnary (threshold+4))⟩ : ThinFactorHost.Cfg)=_
      rw [thinFactorSetBits,thinFactorSetUnits]
      rfl
    · refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some thinFactorEntry,thinFactorInitial,
        Function.update (thinFactorTapes (thinFactorUnary threshold) [] []) 4 []⟩ : ThinFactorHost.Cfg)=_
      rw [thinFactorSetBits]
      simp only [thinFactorWidth,ite_true,List.length_nil,Nat.mul_zero,Nat.add_zero]
      rfl
  | cons bit bits ih =>
    let read := bits.map thinFactorBit
    let saved := thinFactorUnary threshold
    have one : ThinFactorRun (thinFactorCfg (some (.count seen)) saved [] (thinFactorBit bit::read))
        (thinFactorCfg (some (.count true)) (thinFactorUnary (threshold+4)) [] read) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      let bank := thinFactorTapes saved [] (thinFactorBit bit::read)
      have opened : bank 4=thinFactorBit bit::read := rfl
      have units : bank 0=thinFactorUnary threshold := rfl
      change some (TM2.stepAux (thinFactorProgram (.count seen)) thinFactorInitial bank)=_
      simp only [thinFactorProgram,TM2.stepAux,opened,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
        thinFactorFour,thinFactorNext,Function.update_self,Function.update_idem,
        Function.update_of_ne (by decide : (0 : ThinFactorPorts)≠4),units,← thinFactorUnaryFour]
      change some (⟨some (.count true),thinFactorInitial,
        Function.update (Function.update (thinFactorTapes saved [] (thinFactorBit bit::read)) 4 read) 0
          (thinFactorUnary (threshold+4))⟩ : ThinFactorHost.Cfg)=_
      rw [thinFactorSetBits,thinFactorSetUnits]
      rfl
    have rest := ih true (threshold+4)
    have equal : threshold+4*thinFactorWidth seen (bit::bits)=threshold+4+4*thinFactorWidth true bits := by
      cases seen <;> simp only [thinFactorWidth,ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega
    rw [equal]
    simpa only [saved,read,List.map_cons,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using thinFactorThen one rest

private noncomputable def thinFactorConvertRun (amount : ℕ) :
    ThinFactorRun (thinFactorCfg (some thinFactorEntry) (thinFactorUnary amount) [] [])
      (steinerUnaryThinFactorHalted amount) (4*amount+3) := by
  let extra : ThinFactorPorts → ThinFactorWord := fun _ => []
  have free : ∀ port, extra (thinFactorSlots port)=[] := fun _ => rfl
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton thinFactorSlots thinFactorTag .finish extra free
    (initList ThinFactorConvert (encodeSteinerUnaryProductCount amount)) 0 (encodeSteinerUnaryProductCount amount)
    thinFactorEntry thinFactorInitial rfl rfl (by intro port;fin_cases port <;> rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton thinFactorSlots thinFactorTag .finish extra free
    (haltList ThinFactorConvert amount.bits) 3 amount.bits .finish thinFactorInitial rfl rfl
    (by intro port;fin_cases port <;> rfl)
  have run := StackIndexEmbedding.mountedReturn_run thinFactorSlots thinFactorTag .finish extra
    (host := thinFactorProgram) (fun _ => rfl) (steinerUnaryBinaryWordMachine_run amount)
  rw [start,last] at run
  have empty : extra=thinFactorTapes [] [] [] := by
    funext port
    fin_cases port <;> rfl
  rw [empty] at run
  change ThinFactorRun ⟨some thinFactorEntry,thinFactorInitial,
    Function.update (thinFactorTapes [] [] []) 0 ((List.replicate amount true).map thinFactorBit)⟩
    ⟨some .finish,thinFactorInitial,Function.update (thinFactorTapes [] [] []) 3 (amount.bits.map thinFactorBit)⟩ _ at run
  rw [thinFactorSetUnits,thinFactorSetAnswer,List.map_replicate] at run
  have terminal : ThinFactorRun (thinFactorCfg (some .finish) [] (amount.bits.map thinFactorBit) [])
      (steinerUnaryThinFactorHalted amount) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  simpa only [thinFactorCfg,thinFactorUnary,thinFactorTally,Nat.add_assoc] using thinFactorThen run terminal

private theorem thinFactorDimension (n : ℕ) : max 1 n.bits.length = n.log2+1 := by
  by_cases empty : n=0
  · subst n; rfl
  have width : n.size=n.log2+1 := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr ((Nat.log2_lt empty).mp (Nat.lt_succ_self _))
    · exact Nat.succ_le_iff.mpr (Nat.lt_size.mpr (Nat.log2_self_le empty))
  rw [Nat.size_eq_bits_len,width,max_eq_right (by omega)]

/-- The exact factor is returned in time linear in the supplied unary threshold and dimension-bit lengths. -/
noncomputable def steinerUnaryThinFactorMachine_run (n threshold : ℕ) :
    ThinFactorRun (steinerUnaryThinFactorStart threshold n.bits)
      (steinerUnaryThinFactorHalted (thinRoundingFactor n threshold)) (4*threshold+17*n.bits.length+20) := by
  have counted := thinFactorCount false n.bits threshold
  have width : thinFactorWidth false n.bits=n.log2+1 := thinFactorDimension n
  rw [width,← thinRoundingFactor] at counted
  have run := thinFactorThen counted (thinFactorConvertRun (thinRoundingFactor n threshold))
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have length : n.log2+1≤n.bits.length+1 := by
    rw [← thinFactorDimension]
    omega
  change n.bits.length+1+(4*(threshold+4*(n.log2+1))+3)≤_
  omega

end OnlineReachabilityPreservers
