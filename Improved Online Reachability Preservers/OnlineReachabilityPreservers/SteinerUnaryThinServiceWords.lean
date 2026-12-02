import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryThinDenseInputsMachine

/-! Prepare the stack order of the remaining deterministic service words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinServiceWordsConvert := steinerUnaryBinaryWordMachine
private abbrev ThinServiceWordsSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinServiceWordsWord := List ThinServiceWordsSymbol
private abbrev ThinServiceWordsPorts := Fin 12
private abbrev ThinServiceWordsTapes := ThinServiceWordsPorts → ThinServiceWordsWord

private instance : Fintype ThinServiceWordsSymbol := steinerUnaryThinDenseInputsMachine.Γk₀Fin
private instance : Inhabited ThinServiceWordsSymbol := ⟨Sum.inl ()⟩
private instance : DecidableEq ThinServiceWordsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ThinServiceWordsConvert.Λ := ThinServiceWordsConvert.ΛFin

private inductive ThinServiceWordsField where
  | count | ceiling | factor | keys | table
  deriving DecidableEq

private instance : Fintype ThinServiceWordsField where
  elems := {.count,.ceiling,.factor,.keys,.table}
  complete field := by cases field <;> decide

private inductive ThinServiceWordsLabel where
  | copy (field : ThinServiceWordsField)
  | restore (field : ThinServiceWordsField)
  | binary (phase : ThinServiceWordsConvert.Λ)
  deriving Fintype

private abbrev ThinServiceWordsRegister := Option ThinServiceWordsSymbol × Option Bool
private abbrev ThinServiceWordsProgram :=
  StackMachineTag.Program ThinServiceWordsPorts ThinServiceWordsSymbol ThinServiceWordsLabel ThinServiceWordsRegister

private def thinServiceWordsInitial : ThinServiceWordsRegister := (none,none)
private def thinServiceWordsBit (bit : Bool) : ThinServiceWordsSymbol := steinerGraphSeedWordSymbol (some bit)
private def thinServiceWordsUnary (n : ℕ) : ThinServiceWordsWord := List.replicate n (thinServiceWordsBit true)
private def thinServiceWordsBinaryEntry : ThinServiceWordsLabel := .binary ThinServiceWordsConvert.main
private def thinServiceWordsBinarySlots : Fin 4 ↪ ThinServiceWordsPorts := ⟨![3,4,5,6],by decide⟩

private def thinServiceWordsSource : ThinServiceWordsField → ThinServiceWordsPorts
  | .count => 0
  | .ceiling => 6
  | .factor => 1
  | .keys => 2
  | .table => 10

private def thinServiceWordsDestination : ThinServiceWordsField → ThinServiceWordsPorts
  | .count => 3
  | .ceiling => 7
  | .factor => 8
  | .keys => 9
  | .table => 11

private def thinServiceWordsAfter : ThinServiceWordsField → Option ThinServiceWordsLabel
  | .count => some thinServiceWordsBinaryEntry
  | .ceiling => some (.copy .factor)
  | .factor => some (.copy .keys)
  | .keys => some (.copy .table)
  | .table => none

private def thinServiceWordsCopy (field : ThinServiceWordsField) :
    StackWordCopy ThinServiceWordsPorts ThinServiceWordsSymbol ThinServiceWordsLabel ThinServiceWordsRegister where
  source := thinServiceWordsSource field
  scratch := 4
  destination := thinServiceWordsDestination field
  source_scratch := by cases field <;> decide
  source_destination := by cases field <;> decide
  scratch_destination := by cases field <;> decide
  scan := .copy field
  restore := .restore field
  after := thinServiceWordsAfter field
  initial := thinServiceWordsInitial
  record := fun symbol => (symbol,none)
  read := Prod.fst
  read_record _ := rfl

private def thinServiceWordsBinaryTag :
    StackMachineTag Bool ThinServiceWordsSymbol ThinServiceWordsConvert.Λ ThinServiceWordsLabel
      ThinServiceWordsConvert.σ ThinServiceWordsRegister where
  writeSymbol := thinServiceWordsBit
  readSymbol
    | .inr (.inr (.inr bit)) => bit
    | _ => none
  writeRegister := fun state => (none,state)
  readRegister := Prod.snd
  writeLabel := .binary
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServiceWordsProgram : ThinServiceWordsLabel → ThinServiceWordsProgram
  | .copy field => (thinServiceWordsCopy field).scanCode
  | .restore field => (thinServiceWordsCopy field).restorePart.code
  | .binary phase => StackIndexEmbedding.statement thinServiceWordsBinarySlots
      (thinServiceWordsBinaryTag.returningStatement (.copy .ceiling) (ThinServiceWordsConvert.m phase))

/-- Convert the arc tally and keep the original words while
producing the reversed ceiling, factor, dense keys and initial table. -/
abbrev steinerUnaryThinServiceWordsMachine : FinTM2 where
  K := ThinServiceWordsPorts
  k₀ := 0
  k₁ := 7
  Γ _ := ThinServiceWordsSymbol
  Λ := ThinServiceWordsLabel
  σ := ThinServiceWordsRegister
  main := .copy .count
  initialState := thinServiceWordsInitial
  m := thinServiceWordsProgram

private abbrev ThinServiceWordsHost := steinerUnaryThinServiceWordsMachine
private abbrev ThinServiceWordsRun (first last : ThinServiceWordsHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinServiceWordsHost.step first (some last) time

private def thinServiceWordsCfg (phase : Option ThinServiceWordsLabel) (tapes : ThinServiceWordsTapes) : ThinServiceWordsHost.Cfg :=
  ⟨phase,thinServiceWordsInitial,tapes⟩

private def thinServiceWordsBase (m : ℕ) (factor : List Bool) (keys table : ThinServiceWordsWord) : ThinServiceWordsTapes :=
  ![thinServiceWordsUnary m,factor.map thinServiceWordsBit,keys,[],[],[],[],[],[],[],table,[]]

private def thinServiceWordsResult (base : ThinServiceWordsTapes) (count : ThinServiceWordsWord) : ThinServiceWordsTapes :=
  Function.update base 6 count

/-- The four input words occupy separate tapes. -/
def steinerUnaryThinServiceWordsStart (m : ℕ) (factor : List Bool) (keys table : ThinServiceWordsWord) : ThinServiceWordsHost.Cfg :=
  thinServiceWordsCfg (some ThinServiceWordsHost.main) (thinServiceWordsBase m factor keys table)

/-- Return the low-first ceiling and the four reversed words. All original words are restored. -/
def steinerUnaryThinServiceWordsHalted (m : ℕ) (factor : List Bool) (keys table : ThinServiceWordsWord) : ThinServiceWordsHost.Cfg :=
  let base := thinServiceWordsBase m factor keys table
  let ceiling := m.bits.map thinServiceWordsBit
  thinServiceWordsCfg none (Function.update (Function.update (Function.update (Function.update
    (thinServiceWordsResult base ceiling) 7 ceiling.reverse) 8 (base 1).reverse) 9 keys.reverse) 11 table.reverse)

private def thinServiceWordsThen {a b c : ThinServiceWordsHost.Cfg} {x y : ℕ}
    (first : ThinServiceWordsRun a b x) (second : ThinServiceWordsRun b c y) : ThinServiceWordsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinServiceWordsCopyRun (field : ThinServiceWordsField) (tapes : ThinServiceWordsTapes)
    (scratch : tapes 4=[]) :
    let value := tapes (thinServiceWordsSource field)
    let destination := thinServiceWordsDestination field
    ThinServiceWordsRun (thinServiceWordsCfg (some (.copy field)) tapes)
      (thinServiceWordsCfg (thinServiceWordsAfter field)
        (Function.update tapes destination (value.reverse++tapes destination))) (2*value.length+2) :=
  (thinServiceWordsCopy field).run (host := thinServiceWordsProgram) rfl rfl _ tapes rfl scratch

private theorem thinServiceWordsMountBinary (base : ThinServiceWordsTapes)
    (vacant : ∀ i : Fin 4, base (thinServiceWordsBinarySlots i)=[]) (input result : ThinServiceWordsWord) :
    StackIndexEmbedding.tapesAt thinServiceWordsBinarySlots ![input,[],[],result] base =
      Function.update (Function.update base 3 input) 6 result := by
  funext port
  by_cases used : ∃ i, thinServiceWordsBinarySlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i
    · rfl
    · change [] = Function.update (Function.update base 3 input) 6 result 4
      rw [Function.update_of_ne (by decide : (4 : Fin 12)≠6),Function.update_of_ne (by decide : (4 : Fin 12)≠3)]
      exact (vacant 1).symm
    · change [] = Function.update (Function.update base 3 input) 6 result 5
      rw [Function.update_of_ne (by decide : (5 : Fin 12)≠6),Function.update_of_ne (by decide : (5 : Fin 12)≠3)]
      exact (vacant 2).symm
    · rfl
  · have off (i : Fin 4) : thinServiceWordsBinarySlots i≠port := fun eq => used ⟨i,eq⟩
    have differentInput : port≠3 := fun eq => off 0 (by subst port; rfl)
    have differentOutput : port≠6 := fun eq => off 3 (by subst port; rfl)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off,Function.update_of_ne differentOutput,Function.update_of_ne differentInput]

private noncomputable def thinServiceWordsConverted (m : ℕ) (factor : List Bool) (keys table : ThinServiceWordsWord) :
    let base := thinServiceWordsBase m factor keys table
    ThinServiceWordsRun (thinServiceWordsCfg (some thinServiceWordsBinaryEntry) (Function.update base 3 (thinServiceWordsUnary m)))
      (thinServiceWordsCfg (some (.copy .ceiling)) (thinServiceWordsResult base (m.bits.map thinServiceWordsBit))) (4*m+2) := by
  intro base
  let input := encodeSteinerUnaryProductCount m
  let first := initList ThinServiceWordsConvert input
  let last := haltList ThinServiceWordsConvert m.bits
  have child := steinerUnaryBinaryWordMachine_run m
  change EvalsToInTime ThinServiceWordsConvert.step first (some last) (4*m+2) at child
  have converted := StackIndexEmbedding.mountedReturn_run thinServiceWordsBinarySlots thinServiceWordsBinaryTag (.copy .ceiling)
    base (base := ThinServiceWordsConvert.m) (host := thinServiceWordsProgram) (fun _ => rfl) child
  have firstTapes : (fun i => (first.stk i).map thinServiceWordsBit) = ![thinServiceWordsUnary m,[],[],[]] := by
    funext i
    fin_cases i <;> try rfl
    change (List.replicate m true).map thinServiceWordsBit = _
    rw [List.map_replicate]
    rfl
  have lastTapes : (fun i => (last.stk i).map thinServiceWordsBit) = ![[],[],[],m.bits.map thinServiceWordsBit] := by
    funext i
    fin_cases i <;> rfl
  have vacant (i : Fin 4) : base (thinServiceWordsBinarySlots i)=[] := by
    fin_cases i <;> rfl
  change ThinServiceWordsRun ⟨some thinServiceWordsBinaryEntry,thinServiceWordsInitial,StackIndexEmbedding.tapesAt
      thinServiceWordsBinarySlots (fun i => (first.stk i).map thinServiceWordsBit) base⟩
    ⟨some (.copy .ceiling),thinServiceWordsInitial,StackIndexEmbedding.tapesAt
      thinServiceWordsBinarySlots (fun i => (last.stk i).map thinServiceWordsBit) base⟩ _ at converted
  rw [firstTapes,lastTapes,thinServiceWordsMountBinary base vacant,thinServiceWordsMountBinary base vacant] at converted
  have same3 := Function.update_eq_self (3 : Fin 12) base
  have same6 := Function.update_eq_self (6 : Fin 12) (Function.update base 3 (thinServiceWordsUnary m))
  change Function.update base 3 [] = base at same3
  change Function.update (Function.update base 3 (thinServiceWordsUnary m)) 6 [] = _ at same6
  rw [same3,same6] at converted
  exact converted

/-- The conversion and each reversal are charged for the actual field length. -/
noncomputable def steinerUnaryThinServiceWordsMachine_run (m : ℕ) (factor : List Bool) (keys table : ThinServiceWordsWord) :
    ThinServiceWordsRun (steinerUnaryThinServiceWordsStart m factor keys table) (steinerUnaryThinServiceWordsHalted m factor keys table)
      (6*m+2*(m.bits.length+factor.length+keys.length+table.length)+12) := by
  let base := thinServiceWordsBase m factor keys table
  let ceiling := m.bits.map thinServiceWordsBit
  let binary := thinServiceWordsResult base ceiling
  let revCeiling := Function.update binary 7 ceiling.reverse
  let revFactor := Function.update revCeiling 8 (base 1).reverse
  let revKeys := Function.update revFactor 9 keys.reverse
  have copied := thinServiceWordsCopyRun .count base (by rfl)
  change ThinServiceWordsRun (steinerUnaryThinServiceWordsStart m factor keys table)
    (thinServiceWordsCfg (some thinServiceWordsBinaryEntry) (Function.update base 3 ((thinServiceWordsUnary m).reverse++[])))
    (2*(thinServiceWordsUnary m).length+2) at copied
  simp only [List.append_nil,thinServiceWordsUnary,List.reverse_replicate,List.length_replicate] at copied
  have conv := thinServiceWordsConverted m factor keys table
  have revC := thinServiceWordsCopyRun .ceiling binary (by rfl)
  have revF := thinServiceWordsCopyRun .factor revCeiling (by rfl)
  have revK := thinServiceWordsCopyRun .keys revFactor (by rfl)
  have revT := thinServiceWordsCopyRun .table revKeys (by rfl)
  change ThinServiceWordsRun (thinServiceWordsCfg (some (.copy .ceiling)) binary)
    (thinServiceWordsCfg (some (.copy .factor)) (Function.update binary 7 (ceiling.reverse++[])))
    (2*ceiling.length+2) at revC
  change ThinServiceWordsRun (thinServiceWordsCfg (some (.copy .factor)) revCeiling)
    (thinServiceWordsCfg (some (.copy .keys)) (Function.update revCeiling 8 ((base 1).reverse++[])))
    (2*(factor.map thinServiceWordsBit).length+2) at revF
  change ThinServiceWordsRun (thinServiceWordsCfg (some (.copy .keys)) revFactor)
    (thinServiceWordsCfg (some (.copy .table)) (Function.update revFactor 9 (keys.reverse++[]))) (2*keys.length+2) at revK
  change ThinServiceWordsRun (thinServiceWordsCfg (some (.copy .table)) revKeys)
    (thinServiceWordsCfg none (Function.update revKeys 11 (table.reverse++[]))) (2*table.length+2) at revT
  simp only [List.append_nil,ceiling,List.length_map] at revC
  simp only [List.append_nil,List.length_map] at revF
  simp only [List.append_nil] at revK revT
  have all := thinServiceWordsThen (thinServiceWordsThen (thinServiceWordsThen (thinServiceWordsThen
    (thinServiceWordsThen copied conv) revC) revF) revK) revT
  have time : 2*m+2+(4*m+2)+(2*m.bits.length+2)+(2*factor.length+2)+(2*keys.length+2)+(2*table.length+2)=
      6*m+2*(m.bits.length+factor.length+keys.length+table.length)+12 := by omega
  have output : steinerUnaryThinServiceWordsHalted m factor keys table =
      thinServiceWordsCfg none (Function.update revKeys 11 table.reverse) := rfl
  rw [output,← time]
  exact all

end OnlineReachabilityPreservers
