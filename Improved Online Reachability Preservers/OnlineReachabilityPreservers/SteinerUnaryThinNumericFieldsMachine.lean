import OnlineReachabilityPreservers.SteinerUnaryThinFactorMachine
import OnlineReachabilityPreservers.SteinerUnaryThinThresholdMachine
import OnlineReachabilityPreservers.SteinerIntegerBounds
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Compute both exact binary parameters of the thin solver while retaining the original counts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinNumericSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinNumericWord := List ThinNumericSymbol
private abbrev ThinNumericPorts := Fin 16
private abbrev ThinNumericThreshold := steinerUnaryThinThresholdMachine
private abbrev ThinNumericBinary := steinerUnaryBinaryWordMachine
private abbrev ThinNumericFactor := steinerUnaryThinFactorMachine
private instance : Fintype ThinNumericSymbol := ThinNumericFactor.Γk₀Fin
private instance : DecidableEq ThinNumericSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ThinNumericThreshold.Λ := ThinNumericThreshold.ΛFin
private instance : Fintype ThinNumericThreshold.σ := ThinNumericThreshold.σFin
private instance : Fintype ThinNumericBinary.Λ := ThinNumericBinary.ΛFin
private instance : Fintype ThinNumericBinary.σ := ThinNumericBinary.σFin
private instance : Fintype ThinNumericFactor.Λ := ThinNumericFactor.ΛFin
private instance : Fintype ThinNumericFactor.σ := ThinNumericFactor.σFin

private def thinNumericBit (bit : Bool) : ThinNumericSymbol := steinerGraphSeedWordSymbol (some bit)
private def thinNumericCount (n : ℕ) : ThinNumericWord := List.replicate n (thinNumericBit true)
private def thinNumericBits (bits : List Bool) : ThinNumericWord := bits.map thinNumericBit
private def thinNumericRead : ThinNumericSymbol → Option Bool
  | .inr (.inr (.inr (some bit))) => some bit
  | _ => none

private inductive ThinNumericOperand where
  | threshold | dimension | arcs
  deriving DecidableEq

private instance : Fintype ThinNumericOperand where
  elems := {.threshold,.dimension,.arcs}
  complete operand := by cases operand <;> decide

private inductive ThinNumericLabel where
  | copy (operand : ThinNumericOperand) | restore (operand : ThinNumericOperand)
  | threshold (state : ThinNumericThreshold.Λ)
  | binary (arcs : Bool) (state : ThinNumericBinary.Λ)
  | factor (state : ThinNumericFactor.Λ)
  | finish
  deriving Fintype

private abbrev ThinNumericRegister := Option ThinNumericSymbol × ThinNumericThreshold.σ × ThinNumericBinary.σ × ThinNumericFactor.σ
private abbrev ThinNumericCode := StackMachineTag.Program ThinNumericPorts ThinNumericSymbol ThinNumericLabel ThinNumericRegister
private def thinNumericInitial : ThinNumericRegister :=
  (none,ThinNumericThreshold.initialState,ThinNumericBinary.initialState,ThinNumericFactor.initialState)
private def thinNumericRecord (seen : Option ThinNumericSymbol) : ThinNumericRegister :=
  (seen,ThinNumericThreshold.initialState,ThinNumericBinary.initialState,ThinNumericFactor.initialState)
private def thinNumericThresholdEntry : ThinNumericLabel := .threshold ThinNumericThreshold.main
private def thinNumericBinaryEntry (arcs : Bool) : ThinNumericLabel := .binary arcs ThinNumericBinary.main
private def thinNumericFactorEntry : ThinNumericLabel := .factor ThinNumericFactor.main
private def thinNumericBinaryReturn (arcs : Bool) : ThinNumericLabel := if arcs then .finish else thinNumericFactorEntry
private def thinNumericCopyTo : ThinNumericOperand → ThinNumericPorts
  | .dimension => 1
  | _ => 0
private def thinNumericAfterCopy : ThinNumericOperand → ThinNumericLabel
  | .threshold => thinNumericThresholdEntry
  | .dimension => thinNumericBinaryEntry false
  | .arcs => thinNumericBinaryEntry true

private def thinNumericCopy (operand : ThinNumericOperand) :
    StackWordCopy ThinNumericPorts ThinNumericSymbol ThinNumericLabel ThinNumericRegister where
  source := match operand with | .arcs => 14 | _ => 13
  scratch := 15
  destination := thinNumericCopyTo operand
  source_scratch := by cases operand <;> decide
  source_destination := by cases operand <;> decide
  scratch_destination := by cases operand <;> decide
  scan := .copy operand
  restore := .restore operand
  after := some (thinNumericAfterCopy operand)
  initial := thinNumericInitial
  record := thinNumericRecord
  read := Prod.fst
  read_record _ := rfl

private def thinNumericThresholdSlots : Fin 12 ↪ ThinNumericPorts := Fin.castAddEmb 4
private def thinNumericFactorSlots : Fin 5 ↪ ThinNumericPorts := Fin.castAddEmb 11
private def thinNumericBinarySlots (arcs : Bool) : Fin 4 ↪ ThinNumericPorts where
  toFun i := if arcs then ![0,1,2,5] i else ![1,2,3,4] i
  inj' := by
    intro first last same
    cases arcs <;> fin_cases first <;> fin_cases last <;> first | rfl | contradiction

private def thinNumericThresholdTag : StackMachineTag Bool ThinNumericSymbol ThinNumericThreshold.Λ ThinNumericLabel
    ThinNumericThreshold.σ ThinNumericRegister where
  writeSymbol := thinNumericBit
  readSymbol := thinNumericRead
  writeRegister threshold := (none,threshold,ThinNumericBinary.initialState,ThinNumericFactor.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .threshold
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinNumericBinaryTag (arcs : Bool) : StackMachineTag Bool ThinNumericSymbol ThinNumericBinary.Λ ThinNumericLabel
    ThinNumericBinary.σ ThinNumericRegister where
  writeSymbol := thinNumericBit
  readSymbol := thinNumericRead
  writeRegister binary := (none,ThinNumericThreshold.initialState,binary,ThinNumericFactor.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .binary arcs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinNumericFactorTag : StackMachineTag ThinNumericSymbol ThinNumericSymbol ThinNumericFactor.Λ ThinNumericLabel
    ThinNumericFactor.σ ThinNumericRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister factor := (none,ThinNumericThreshold.initialState,ThinNumericBinary.initialState,factor)
  readRegister := fun r => r.2.2.2
  writeLabel := .factor
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinNumericProgram : ThinNumericLabel → ThinNumericCode
  | .copy operand => (thinNumericCopy operand).scanCode
  | .restore operand => (thinNumericCopy operand).restorePart.code
  | .threshold state => StackIndexEmbedding.statement thinNumericThresholdSlots
      (thinNumericThresholdTag.returningStatement (.copy .dimension) (ThinNumericThreshold.m state))
  | .binary arcs state => StackIndexEmbedding.statement (thinNumericBinarySlots arcs)
      ((thinNumericBinaryTag arcs).returningStatement (thinNumericBinaryReturn arcs) (ThinNumericBinary.m state))
  | .factor state => StackIndexEmbedding.statement thinNumericFactorSlots
      (thinNumericFactorTag.returningStatement (.copy .arcs) (ThinNumericFactor.m state))
  | .finish => load (fun _ => thinNumericInitial) halt

/-- Use the exact threshold, binary conversion, and rounding-factor machines on live unary counts. -/
abbrev steinerUnaryThinNumericFieldsMachine : FinTM2 where
  K := ThinNumericPorts
  k₀ := 13
  k₁ := 3
  Γ _ := ThinNumericSymbol
  Λ := ThinNumericLabel
  σ := ThinNumericRegister
  main := .copy .threshold
  initialState := thinNumericInitial
  m := thinNumericProgram

private abbrev ThinNumericHost := steinerUnaryThinNumericFieldsMachine
private def thinNumericBank (n m : ℕ) (carry : ThinNumericWord) : ThinNumericPorts → ThinNumericWord :=
  ![[],[],[],[],[],[],[],[],[],[],[],[],carry,thinNumericCount n,thinNumericCount m,[]]
private def thinNumericCfg (label : Option ThinNumericLabel) (tapes : ThinNumericPorts → ThinNumericWord) : ThinNumericHost.Cfg :=
  ⟨label,thinNumericInitial,tapes⟩
private abbrev ThinNumericRun (first last : ThinNumericHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinNumericHost.step first (some last) ticks

/-- Keep both original counts and an independent continuation on their own stacks. -/
def steinerUnaryThinNumericFieldsStart (n m : ℕ) (carry : ThinNumericWord) : ThinNumericHost.Cfg :=
  thinNumericCfg (some ThinNumericHost.main) (thinNumericBank n m carry)

/-- The returned words are the exact rounding factor and the capacity ceiling in low-first binary. -/
def steinerUnaryThinNumericFieldsHalted (n m : ℕ) (carry : ThinNumericWord) : ThinNumericHost.Cfg :=
  thinNumericCfg none (Function.update (Function.update (thinNumericBank n m carry) 3
    (thinNumericBits (thinRoundingFactor n (steinerThinThreshold n)).bits)) 5 (thinNumericBits m.bits))

private def thinNumericThen {first middle last : ThinNumericHost.Cfg} {x y : ℕ}
    (before : ThinNumericRun first middle x) (after : ThinNumericRun middle last y) : ThinNumericRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinNumericCopyRun (operand : ThinNumericOperand) (value : ℕ) (tapes : ThinNumericPorts → ThinNumericWord)
    (input : tapes (thinNumericCopy operand).source=thinNumericCount value)
    (empty : tapes (thinNumericCopyTo operand)=[]) (scratch : tapes 15=[]) :
    ThinNumericRun (thinNumericCfg (some (.copy operand)) tapes)
      (thinNumericCfg (some (thinNumericAfterCopy operand))
        (Function.update tapes (thinNumericCopyTo operand) (thinNumericCount value))) (2*value+2) := by
  have run := (thinNumericCopy operand).run (host := thinNumericProgram) rfl rfl (thinNumericCount value) tapes input scratch
  change ThinNumericRun (thinNumericCfg (some (.copy operand)) tapes)
    (thinNumericCfg (some (thinNumericAfterCopy operand)) (Function.update tapes (thinNumericCopyTo operand)
      ((thinNumericCount value).reverse++tapes (thinNumericCopyTo operand)))) (2*(thinNumericCount value).length+2) at run
  simpa only [empty,thinNumericCount,List.reverse_replicate,List.append_nil,List.length_replicate] using run

private noncomputable def thinNumericThresholdRun (n m : ℕ) (carry : ThinNumericWord) :
    ThinNumericRun (thinNumericCfg (some thinNumericThresholdEntry)
      (Function.update (thinNumericBank n m carry) 0 (thinNumericCount n)))
      (thinNumericCfg (some (.copy .dimension))
        (Function.update (thinNumericBank n m carry) 0 (thinNumericCount (steinerThinThreshold n))))
      (steinerUnaryThinThresholdTime n) := by
  let bank := thinNumericBank n m carry
  let source := encodeSteinerUnaryThinThreshold n
  let target := steinerUnaryThinThresholdAnswer n
  have free : ∀ i, bank (thinNumericThresholdSlots i)=[] := by intro i; fin_cases i <;> rfl
  have opened := StackIndexEmbedding.mountedReturn_mappedSingleton thinNumericThresholdSlots thinNumericThresholdTag
    (.copy .dimension) bank free (initList ThinNumericThreshold source) 0 source thinNumericThresholdEntry thinNumericInitial
    rfl rfl (by intro i; fin_cases i <;> rfl)
  have returned := StackIndexEmbedding.mountedReturn_mappedSingleton thinNumericThresholdSlots thinNumericThresholdTag
    (.copy .dimension) bank free (haltList ThinNumericThreshold target) 0 target (.copy .dimension) thinNumericInitial
    rfl rfl (by intro i; fin_cases i <;> rfl)
  have run := StackIndexEmbedding.mountedReturn_run thinNumericThresholdSlots thinNumericThresholdTag
    (.copy .dimension) bank (base := ThinNumericThreshold.m) (host := thinNumericProgram) (fun _ => rfl)
    (steinerUnaryThinThresholdMachine_run n)
  rw [opened,returned] at run
  change ThinNumericRun (thinNumericCfg (some thinNumericThresholdEntry)
    (Function.update bank 0 (source.map thinNumericBit)))
    (thinNumericCfg (some (.copy .dimension)) (Function.update bank 0 (target.map thinNumericBit)))
    (steinerUnaryThinThresholdTime source.length) at run
  rw [show source.length=n from List.length_replicate,
    show source.map thinNumericBit=thinNumericCount n from List.map_replicate,
    show target.map thinNumericBit=thinNumericCount (steinerThinThreshold n) from List.map_replicate] at run
  exact run

private def thinNumericBinaryBank (arcs : Bool) (n m : ℕ) (carry keep : ThinNumericWord) : ThinNumericPorts → ThinNumericWord :=
  Function.update (thinNumericBank n m carry) (if arcs then 3 else 0) keep

private noncomputable def thinNumericBinaryRun (arcs : Bool) (n m size : ℕ) (carry keep : ThinNumericWord) :
    let bank := thinNumericBinaryBank arcs n m carry keep
    ThinNumericRun (thinNumericCfg (some (thinNumericBinaryEntry arcs))
      (Function.update bank (thinNumericBinarySlots arcs 0) (thinNumericCount size)))
      (thinNumericCfg (some (thinNumericBinaryReturn arcs))
        (Function.update bank (thinNumericBinarySlots arcs 3) (thinNumericBits size.bits))) (4*size+2) := by
  intro bank
  let source := encodeSteinerUnaryProductCount size
  have free : ∀ i, bank (thinNumericBinarySlots arcs i)=[] := by cases arcs <;> intro i <;> fin_cases i <;> rfl
  have opened := StackIndexEmbedding.mountedReturn_mappedSingleton (thinNumericBinarySlots arcs) (thinNumericBinaryTag arcs)
    (thinNumericBinaryReturn arcs) bank free (initList ThinNumericBinary source) 0 source (thinNumericBinaryEntry arcs)
    thinNumericInitial rfl rfl (by intro i; fin_cases i <;> rfl)
  have returned := StackIndexEmbedding.mountedReturn_mappedSingleton (thinNumericBinarySlots arcs) (thinNumericBinaryTag arcs)
    (thinNumericBinaryReturn arcs) bank free (haltList ThinNumericBinary size.bits) 3 size.bits (thinNumericBinaryReturn arcs)
    thinNumericInitial rfl rfl (by intro i; fin_cases i <;> rfl)
  have run := StackIndexEmbedding.mountedReturn_run (thinNumericBinarySlots arcs) (thinNumericBinaryTag arcs)
    (thinNumericBinaryReturn arcs) bank (base := ThinNumericBinary.m) (host := thinNumericProgram) (fun _ => rfl)
    (steinerUnaryBinaryWordMachine_run size)
  rw [opened,returned] at run
  change ThinNumericRun (thinNumericCfg (some (thinNumericBinaryEntry arcs))
    (Function.update bank (thinNumericBinarySlots arcs 0) (source.map thinNumericBit)))
    (thinNumericCfg (some (thinNumericBinaryReturn arcs))
      (Function.update bank (thinNumericBinarySlots arcs 3) (thinNumericBits size.bits))) _ at run
  rw [show source.map thinNumericBit=thinNumericCount size from List.map_replicate] at run
  exact run

private theorem thinNumericFactorTapes (active : Fin 5 → ThinNumericWord) (extra wanted : ThinNumericPorts → ThinNumericWord)
    (inside : ∀ port, wanted (thinNumericFactorSlots port)=active port)
    (outside : ∀ port, 5≤port.val → wanted port=extra port) :
    StackIndexEmbedding.tapesAt thinNumericFactorSlots active extra=wanted := by
  funext port
  by_cases low : port.val<5
  · let small : Fin 5 := ⟨port.val,low⟩
    have fits : thinNumericFactorSlots small=port := Fin.ext rfl
    rw [← fits,StackIndexEmbedding.tapesAt_image,inside]
  · have excludes (small : Fin 5) : thinNumericFactorSlots small≠port := by
      intro same
      exact low (by rw [← congrArg Fin.val same]; exact small.isLt)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ excludes,← outside port (Nat.not_lt.mp low)]

private noncomputable def thinNumericFactorRun (n m : ℕ) (carry : ThinNumericWord) :
    let bank := thinNumericBank n m carry
    let threshold := steinerThinThreshold n
    let factor := thinRoundingFactor n threshold
    ThinNumericRun (thinNumericCfg (some thinNumericFactorEntry)
      (Function.update (Function.update bank 0 (thinNumericCount threshold)) 4 (thinNumericBits n.bits)))
      (thinNumericCfg (some (.copy .arcs)) (Function.update bank 3 (thinNumericBits factor.bits)))
      (4*threshold+17*n.bits.length+20) := by
  intro bank threshold factor
  let first := steinerUnaryThinFactorStart threshold n.bits
  let last := steinerUnaryThinFactorHalted factor
  let input := Function.update (Function.update bank 0 (thinNumericCount threshold)) 4 (thinNumericBits n.bits)
  let output := Function.update bank 3 (thinNumericBits factor.bits)
  let mount := StackIndexEmbedding.mountedReturn thinNumericFactorSlots thinNumericFactorTag (.copy .arcs) bank
  have before : mount first=thinNumericCfg (some thinNumericFactorEntry) input := by
    change (⟨some thinNumericFactorEntry,thinNumericInitial,
      StackIndexEmbedding.tapesAt thinNumericFactorSlots (fun i => (first.stk i).map id) bank⟩ : ThinNumericHost.Cfg)=_
    simp only [List.map_id]
    apply congrArg (thinNumericCfg (some thinNumericFactorEntry))
    apply thinNumericFactorTapes
    · intro i; fin_cases i <;> rfl
    · intro i outside
      have apart (j : Fin 5) : i≠thinNumericFactorSlots j := by
        intro same
        have short := j.isLt
        have valEq := congrArg Fin.val same
        change i.val=j.val at valEq
        omega
      exact (Function.update_of_ne (apart 4) _ _).trans (Function.update_of_ne (apart 0) _ _)
  have after : mount last=thinNumericCfg (some (.copy .arcs)) output := by
    change (⟨some (.copy .arcs),thinNumericInitial,
      StackIndexEmbedding.tapesAt thinNumericFactorSlots (fun i => (last.stk i).map id) bank⟩ : ThinNumericHost.Cfg)=_
    simp only [List.map_id]
    apply congrArg (thinNumericCfg (some (.copy .arcs)))
    apply thinNumericFactorTapes
    · intro i; fin_cases i <;> rfl
    · intro i outside
      have apart : i≠(3 : ThinNumericPorts) := by intro same; rw [same] at outside; omega
      exact Function.update_of_ne apart _ _
  have run := StackIndexEmbedding.mountedReturn_run thinNumericFactorSlots thinNumericFactorTag (.copy .arcs) bank
    (base := ThinNumericFactor.m) (host := thinNumericProgram) (fun _ => rfl) (steinerUnaryThinFactorMachine_run n threshold)
  change ThinNumericRun (mount first) (mount last) (4*threshold+17*n.bits.length+20) at run
  rw [before,after] at run
  exact run

/-- A polynomial clock in the original vertex and distinct arc counts. -/
def steinerUnaryThinNumericFieldsTime (n m : ℕ) : ℕ := steinerUnaryThinThresholdTime n+29*n+6*m+31

/-- Compute the exact thin factor and ceiling, with both unary counts and the continuation untouched. -/
noncomputable def steinerUnaryThinNumericFieldsMachine_run (n m : ℕ) (carry : ThinNumericWord) :
    ThinNumericRun (steinerUnaryThinNumericFieldsStart n m carry) (steinerUnaryThinNumericFieldsHalted n m carry)
      (steinerUnaryThinNumericFieldsTime n m) := by
  let bank := thinNumericBank n m carry
  let threshold := steinerThinThreshold n
  let factor := thinRoundingFactor n threshold
  let held := Function.update bank 0 (thinNumericCount threshold)
  let finished := Function.update bank 3 (thinNumericBits factor.bits)
  have copyFirst := thinNumericCopyRun .threshold n bank rfl rfl rfl
  have takeThreshold := thinNumericThresholdRun n m carry
  have copyN := thinNumericCopyRun .dimension n held rfl rfl rfl
  have convertN := thinNumericBinaryRun false n m n carry (thinNumericCount threshold)
  have takeFactor := thinNumericFactorRun n m carry
  have copyM := thinNumericCopyRun .arcs m finished rfl rfl rfl
  have convertM := thinNumericBinaryRun true n m m carry (thinNumericBits factor.bits)
  have stop : ThinNumericRun
      (thinNumericCfg (some .finish) (Function.update finished 5 (thinNumericBits m.bits)))
      (steinerUnaryThinNumericFieldsHalted n m carry) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have prepared := thinNumericThen (thinNumericThen copyFirst takeThreshold) (thinNumericThen copyN convertN)
  have rounding := thinNumericThen prepared takeFactor
  have ceiling := thinNumericThen (thinNumericThen copyM convertM) stop
  have all := thinNumericThen rounding ceiling
  have thresholdLe : threshold≤n := steinerThinThreshold_le_vertices n
  have widthLe : n.bits.length≤n := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change ((2*n+2+steinerUnaryThinThresholdTime n)+(2*n+2+(4*n+2))+(4*threshold+17*n.bits.length+20))+
    (2*m+2+(4*m+2)+1)≤steinerUnaryThinNumericFieldsTime n m
  unfold steinerUnaryThinNumericFieldsTime
  omega

end OnlineReachabilityPreservers
