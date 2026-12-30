import OnlineReachabilityPreservers.SteinerUnaryThinDenseZeroMachine
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryArcEnumerationMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Build the dense ordered keys and their matching initial table from the original counts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DenseInputsSymbol := SteinerGraphSeedStartSymbol
private abbrev DenseInputsWord := List DenseInputsSymbol
private abbrev DenseInputsPorts := Fin (8+8)
private abbrev DenseInputsZeros := steinerUnaryThinDenseZeroMachine
private abbrev DenseInputsEnum := steinerUnaryArcEnumerationMachine
private instance : Fintype DenseInputsSymbol := DenseInputsZeros.Γk₀Fin
private instance : DecidableEq DenseInputsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype DenseInputsZeros.Λ := DenseInputsZeros.ΛFin
private instance : Fintype DenseInputsZeros.σ := DenseInputsZeros.σFin
private instance : Fintype DenseInputsEnum.Λ := DenseInputsEnum.ΛFin
private instance : Fintype DenseInputsEnum.σ := DenseInputsEnum.σFin

private def denseInputsCount (n : ℕ) : DenseInputsWord := List.replicate n (steinerGraphSeedWordSymbol (some true))

private inductive DenseInputsOperand where
  | width | dimension | keys
  deriving DecidableEq

private instance : Fintype DenseInputsOperand where
  elems := {.width,.dimension,.keys}
  complete operand := by cases operand <;> decide

private inductive DenseInputsLabel where
  | copy (operand : DenseInputsOperand) | restore (operand : DenseInputsOperand)
  | zeros (state : DenseInputsZeros.Λ)
  | enumerate (state : DenseInputsEnum.Λ)
  | finish
  deriving Fintype

private abbrev DenseInputsRegister := Option DenseInputsSymbol × DenseInputsZeros.σ × DenseInputsEnum.σ
private abbrev DenseInputsCode := StackMachineTag.Program DenseInputsPorts DenseInputsSymbol DenseInputsLabel DenseInputsRegister
private def denseInputsInitial : DenseInputsRegister := (none,DenseInputsZeros.initialState,DenseInputsEnum.initialState)
private def denseInputsSee (seen : Option DenseInputsSymbol) : DenseInputsRegister :=
  (seen,DenseInputsZeros.initialState,DenseInputsEnum.initialState)
private def denseInputsZeroEntry : DenseInputsLabel := .zeros DenseInputsZeros.main
private def denseInputsEnumEntry : DenseInputsLabel := .enumerate DenseInputsEnum.main
private def denseInputsDestination : DenseInputsOperand → DenseInputsPorts
  | .width => 5
  | .dimension => 6
  | .keys => 8
private def denseInputsAfterCopy : DenseInputsOperand → DenseInputsLabel
  | .width => .copy .dimension
  | .dimension => denseInputsZeroEntry
  | .keys => denseInputsEnumEntry

private def denseInputsCopy (operand : DenseInputsOperand) :
    StackWordCopy DenseInputsPorts DenseInputsSymbol DenseInputsLabel DenseInputsRegister where
  source := match operand with | .width => 14 | _ => 13
  scratch := 15
  destination := denseInputsDestination operand
  source_scratch := by cases operand <;> decide
  source_destination := by cases operand <;> decide
  scratch_destination := by cases operand <;> decide
  scan := .copy operand
  restore := .restore operand
  after := some (denseInputsAfterCopy operand)
  initial := denseInputsInitial
  record := denseInputsSee
  read := Prod.fst
  read_record _ := rfl

private def denseInputsZeroSlots : Fin 8 ↪ DenseInputsPorts := Fin.castAddEmb 8
private def denseInputsEnumSlots : Fin 5 ↪ DenseInputsPorts := (Fin.natAddEmb 8).trans (Fin.castAddEmb 3)

private def denseInputsZeroTag : StackMachineTag DenseInputsSymbol DenseInputsSymbol DenseInputsZeros.Λ DenseInputsLabel
    DenseInputsZeros.σ DenseInputsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,DenseInputsEnum.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .zeros
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def denseInputsEnumTag : StackMachineTag (Option Bool) DenseInputsSymbol DenseInputsEnum.Λ DenseInputsLabel
    DenseInputsEnum.σ DenseInputsRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr bit)) => some bit
    | _ => none
  writeRegister state := (none,DenseInputsZeros.initialState,state)
  readRegister := fun r => r.2.2
  writeLabel := .enumerate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def denseInputsProgram : DenseInputsLabel → DenseInputsCode
  | .copy operand => (denseInputsCopy operand).scanCode
  | .restore operand => (denseInputsCopy operand).restorePart.code
  | .zeros state => StackIndexEmbedding.statement denseInputsZeroSlots
    (denseInputsZeroTag.returningStatement (.copy .keys) (DenseInputsZeros.m state))
  | .enumerate state => StackIndexEmbedding.statement denseInputsEnumSlots
    (denseInputsEnumTag.returningStatement .finish (DenseInputsEnum.m state))
  | .finish => load (fun _ => denseInputsInitial) halt

/-- Use the live dimension for both native routines, retaining the two original counts. -/
abbrev steinerUnaryThinDenseInputsMachine : FinTM2 where
  K := DenseInputsPorts
  k₀ := 13
  k₁ := 8
  Γ _ := DenseInputsSymbol
  Λ := DenseInputsLabel
  σ := DenseInputsRegister
  main := .copy .width
  initialState := denseInputsInitial
  m := denseInputsProgram

private abbrev DenseInputsHost := steinerUnaryThinDenseInputsMachine
private def denseInputsCounts (n m : ℕ) : Fin 8 → DenseInputsWord :=
  ![[],[],[],[],[],denseInputsCount n,denseInputsCount m,[]]
private def denseInputsTapes (n m : ℕ) (low : Fin 8 → DenseInputsWord) : DenseInputsPorts → DenseInputsWord :=
  Fin.addCases low (denseInputsCounts n m)
private def denseInputsCfg (label : Option DenseInputsLabel) (tapes : DenseInputsPorts → DenseInputsWord) : DenseInputsHost.Cfg :=
  ⟨label,denseInputsInitial,tapes⟩
private abbrev DenseInputsRun (first last : DenseInputsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime DenseInputsHost.step first (some last) ticks

/-- The input supplies the two actual unary counts on their own live tapes. -/
def steinerUnaryThinDenseInputsStart (n m : ℕ) : DenseInputsHost.Cfg :=
  denseInputsCfg (some DenseInputsHost.main) (denseInputsTapes n m fun _ => [])

/-- Return the native zero-table block, the ordered keys and the original counts. -/
noncomputable def steinerUnaryThinDenseInputsHalted (n m : ℕ) : DenseInputsHost.Cfg :=
  denseInputsCfg none (Function.update (denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk)
    8 (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)))

private def denseInputsThen {first middle last : DenseInputsHost.Cfg} {x y : ℕ}
    (before : DenseInputsRun first middle x) (after : DenseInputsRun middle last y) : DenseInputsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def denseInputsCopyRun (operand : DenseInputsOperand) (value : ℕ) (tapes : DenseInputsPorts → DenseInputsWord)
    (source : tapes (denseInputsCopy operand).source=denseInputsCount value)
    (empty : tapes (denseInputsDestination operand)=[]) (scratch : tapes 15=[]) :
    DenseInputsRun (denseInputsCfg (some (.copy operand)) tapes)
      (denseInputsCfg (some (denseInputsAfterCopy operand))
        (Function.update tapes (denseInputsDestination operand) (denseInputsCount value))) (2*value+2) := by
  have run := (denseInputsCopy operand).run (host := denseInputsProgram) rfl rfl (denseInputsCount value) tapes source scratch
  change DenseInputsRun (denseInputsCfg (some (.copy operand)) tapes)
    (denseInputsCfg (some (denseInputsAfterCopy operand)) (Function.update tapes (denseInputsDestination operand)
      ((denseInputsCount value).reverse++tapes (denseInputsDestination operand)))) (2*(denseInputsCount value).length+2) at run
  simpa only [empty,denseInputsCount,List.reverse_replicate,List.append_nil,List.length_replicate] using run

private noncomputable def denseInputsZeroMounted (n m : ℕ) (state : DenseInputsZeros.Cfg) : DenseInputsHost.Cfg :=
  StackIndexEmbedding.mountedReturn denseInputsZeroSlots denseInputsZeroTag (.copy .keys)
    (denseInputsTapes n m fun _ => []) state

private theorem denseInputsZeroMounted_tapes (n m : ℕ) (state : DenseInputsZeros.Cfg) :
    (denseInputsZeroMounted n m state).stk=denseInputsTapes n m state.stk := by
  change StackIndexEmbedding.tapesAt denseInputsZeroSlots (fun i => (state.stk i).map id)
    (denseInputsTapes n m fun _ => []) = _
  simp only [List.map_id]
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    simp only [denseInputsTapes,Fin.addCases_left]
    change StackIndexEmbedding.tapesAt denseInputsZeroSlots state.stk (denseInputsTapes n m fun _ => [])
      (denseInputsZeroSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [denseInputsTapes,Fin.addCases_right]
    · intro child same
      have value := congrArg Fin.val same
      change child.val=8+i.val at value
      exact (Nat.not_le.mpr child.isLt) (by omega)

private noncomputable def denseInputsZeroRun (n m : ℕ) :
    DenseInputsRun (denseInputsCfg (some denseInputsZeroEntry) (denseInputsTapes n m (steinerUnaryThinDenseZeroStart n m).stk))
      (denseInputsCfg (some (.copy .keys)) (denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk))
      (steinerUnaryThinDenseZeroTime n m) := by
  have child := steinerUnaryThinDenseZeroMachine_run n m
  have joined := StackIndexEmbedding.mountedReturn_run denseInputsZeroSlots denseInputsZeroTag (.copy .keys)
    (denseInputsTapes n m fun _ => []) (base := DenseInputsZeros.m) (host := denseInputsProgram) (fun _ => rfl) child
  let start := steinerUnaryThinDenseZeroStart n m
  let stop := steinerUnaryThinDenseZeroHalted n m
  change DenseInputsRun (denseInputsZeroMounted n m start) (denseInputsZeroMounted n m stop) _ at joined
  have before : denseInputsZeroMounted n m start=denseInputsCfg (some denseInputsZeroEntry) (denseInputsTapes n m start.stk) :=
    congrArg (TM2.Cfg.mk (some denseInputsZeroEntry) denseInputsInitial) (denseInputsZeroMounted_tapes n m start)
  have after : denseInputsZeroMounted n m stop=denseInputsCfg (some (.copy .keys)) (denseInputsTapes n m stop.stk) :=
    congrArg (TM2.Cfg.mk (some (DenseInputsLabel.copy .keys)) denseInputsInitial) (denseInputsZeroMounted_tapes n m stop)
  rw [before,after] at joined
  exact joined

private noncomputable def denseInputsEnumRun (n m : ℕ) :
    let bank := denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk
    DenseInputsRun (denseInputsCfg (some denseInputsEnumEntry) (Function.update bank 8 (denseInputsCount n)))
      (denseInputsCfg (some .finish) (Function.update bank 8 (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n))))
      (2*n^3+5*n^2+6*n+3) := by
  intro bank
  let input := encodeSteinerUnaryArcEnumerationInput n
  let output := steinerUnaryArcEnumerationAnswer n
  have free (i : Fin 5) : bank (denseInputsEnumSlots i)=[] := by
    fin_cases i <;> rfl
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton denseInputsEnumSlots denseInputsEnumTag .finish
    bank free (initList DenseInputsEnum input) 0 input denseInputsEnumEntry denseInputsInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton denseInputsEnumSlots denseInputsEnumTag .finish
    bank free (haltList DenseInputsEnum output) 0 output .finish denseInputsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run denseInputsEnumSlots denseInputsEnumTag .finish bank
    (base := DenseInputsEnum.m) (host := denseInputsProgram) (fun _ => rfl) (steinerUnaryArcEnumerationMachine_run n)
  rw [start,finish] at run
  change DenseInputsRun (denseInputsCfg (some denseInputsEnumEntry) (Function.update bank 8 (input.map steinerGraphSeedWordSymbol)))
    (denseInputsCfg (some .finish) (Function.update bank 8 (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)))) _ at run
  rw [show input.map steinerGraphSeedWordSymbol=denseInputsCount n from List.map_replicate] at run
  exact run

/-- Count both native subroutines and all copies of the supplied unary counts. -/
def steinerUnaryThinDenseInputsTime (n m : ℕ) : ℕ := steinerUnaryThinDenseZeroTime n m+2*n^3+5*n^2+10*n+2*m+10

/-- Build matching dense keys and zero cells with one finite machine. -/
noncomputable def steinerUnaryThinDenseInputsMachine_run (n m : ℕ) :
    DenseInputsRun (steinerUnaryThinDenseInputsStart n m) (steinerUnaryThinDenseInputsHalted n m)
      (steinerUnaryThinDenseInputsTime n m) := by
  let initial := denseInputsTapes n m (fun _ => [])
  let width := Function.update initial 5 (denseInputsCount m)
  have copyWidth := denseInputsCopyRun .width m initial rfl rfl rfl
  have copyN := denseInputsCopyRun .dimension n width rfl rfl rfl
  have beforeZeros : Function.update width 6 (denseInputsCount n)=denseInputsTapes n m (steinerUnaryThinDenseZeroStart n m).stk := by
    funext i
    fin_cases i <;> rfl
  change DenseInputsRun (denseInputsCfg (some (.copy .dimension)) width)
    (denseInputsCfg (some denseInputsZeroEntry) (Function.update width 6 (denseInputsCount n))) (2*n+2) at copyN
  rw [beforeZeros] at copyN
  have zeros := denseInputsZeroRun n m
  let bank := denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk
  have copyKeys := denseInputsCopyRun .keys n bank rfl rfl rfl
  have listed := denseInputsEnumRun n m
  have stop : DenseInputsRun
      (denseInputsCfg (some .finish) (Function.update bank 8 (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n))))
      (steinerUnaryThinDenseInputsHalted n m) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have table := denseInputsThen (denseInputsThen copyWidth copyN) zeros
  have keys := denseInputsThen (denseInputsThen copyKeys listed) stop
  have all := denseInputsThen table keys
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (2*m+2+(2*n+2)+steinerUnaryThinDenseZeroTime n m)+(2*n+2+(2*n^3+5*n^2+6*n+3)+1)≤
    steinerUnaryThinDenseInputsTime n m
  unfold steinerUnaryThinDenseInputsTime
  omega

theorem steinerUnaryThinDenseInputsHalted_output (n m : ℕ) :
    (steinerUnaryThinDenseInputsHalted n m).stk 3=steinerUnaryThinZeroTableAnswer (n*n) (m+1) ∧
      (steinerUnaryThinDenseInputsHalted n m).stk 8=encodeSteinerUnaryCutRowStream (steinerAllArcQueries n) := by
  constructor
  · change Function.update (denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk) 8
      (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)) 3 = _
    rw [Function.update_of_ne (by decide : (3 : DenseInputsPorts)≠8)]
    change (steinerUnaryThinDenseZeroHalted n m).stk 3=_
    exact steinerUnaryThinDenseZeroHalted_output n m
  · change Function.update (denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk) 8
      (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)) 8 = _
    rw [Function.update_self]

/-- Record every live field after initialization, including the original counts and the reusable zero cell. -/
theorem steinerUnaryThinDenseInputsHalted_tapes (n m : ℕ) :
    let zeroCell := List.replicate (m+1) (steinerGraphSeedWordSymbol (some false))++[steinerGraphSeedWordSymbol none]
    let nWord := List.replicate n (steinerGraphSeedWordSymbol (some true))
    let mWord := List.replicate m (steinerGraphSeedWordSymbol (some true))
    let cells := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
    let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
    (steinerUnaryThinDenseInputsHalted n m).stk =
      ![[],zeroCell.reverse,[],cells,[],[],nWord,[],keys,[],[],[],[],nWord,mWord,[]] := by
  intro zeroCell nWord mWord cells keys
  change Function.update (denseInputsTapes n m (steinerUnaryThinDenseZeroHalted n m).stk) 8 keys = _
  rw [steinerUnaryThinDenseZeroHalted_tapes]
  funext port
  refine Fin.addCases (m := 8) (n := 8) ?_ ?_ port
  · intro i
    have different : Fin.castAdd 8 i ≠ (8 : DenseInputsPorts) := by
      intro eq
      have pos := congrArg Fin.val eq
      change i.val=8 at pos
      omega
    rw [Function.update_of_ne different]
    simp only [denseInputsTapes,Fin.addCases_left]
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

end OnlineReachabilityPreservers
