import OnlineReachabilityPreservers.SteinerRawBinaryAdditionMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Return the exact raw binary sum in the ordinary word alphabet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev WordSumAdder := steinerRawBinaryAdditionMachine
private abbrev WordSumSymbol := SteinerAlignmentSymbol
private instance : Fintype WordSumAdder.Λ := WordSumAdder.ΛFin
private instance : Fintype WordSumAdder.σ := WordSumAdder.σFin

private inductive WordSumLabel where
  | add (label : WordSumAdder.Λ) | unpack | restore
  deriving Fintype

private abbrev WordSumRegister := Option WordSumSymbol × WordSumAdder.σ
private abbrev WordSumProgram := StackMachineTag.Program (Fin 4) WordSumSymbol WordSumLabel WordSumRegister

private def wordSumInitial : WordSumRegister := (none,WordSumAdder.initialState)
private def wordSumEnter : WordSumLabel := .add WordSumAdder.main
private def wordSumPop (slot : Fin 4) (rest : WordSumProgram) : WordSumProgram :=
  pop slot (fun _ symbol => (symbol,WordSumAdder.initialState)) rest
private def wordSumNext (label : WordSumLabel) : WordSumProgram :=
  load (fun _ => wordSumInitial) (goto fun _ => label)
private def wordSumStop : WordSumProgram := load (fun _ => wordSumInitial) halt

private def wordSumUnpack : WordSumSymbol → WordSumSymbol
  | .inr digit => .inl (some digit.1)
  | .inl word => .inl word

private def wordSumSlots : Fin 3 ↪ Fin 4 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)

private def wordSumTag : StackMachineTag WordSumSymbol WordSumSymbol WordSumAdder.Λ WordSumLabel
    WordSumAdder.σ WordSumRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .add
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def wordSumProgram : WordSumLabel → WordSumProgram
  | .add label => StackIndexEmbedding.statement wordSumSlots (wordSumTag.returningStatement .unpack (WordSumAdder.m label))
  | .unpack => wordSumPop 0 <|
      branch (fun r => r.1.isSome)
        (push 3 (fun r => wordSumUnpack (r.1.getD (.inl none))) (wordSumNext .unpack))
        (wordSumNext .restore)
  | .restore => wordSumPop 3 <|
      branch (fun r => r.1.isSome)
        (push 0 (fun r => r.1.getD (.inl none)) (wordSumNext .restore))
        wordSumStop

/-- Compute the sum of two separately framed binary words and return reusable word digits. -/
abbrev steinerRawBinaryWordSumMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := WordSumSymbol
  Λ := WordSumLabel
  main := wordSumEnter
  σ := WordSumRegister
  initialState := wordSumInitial
  m := wordSumProgram

private def wordSumTapes (live saved : List WordSumSymbol) (i : Fin 4) : List WordSumSymbol :=
  if i = 0 then live else if i = 3 then saved else []

private def wordSumCfg (label : Option WordSumLabel) (live saved : List WordSumSymbol) : steinerRawBinaryWordSumMachine.Cfg :=
  ⟨label,wordSumInitial,wordSumTapes live saved⟩

private theorem wordSumUpdateLive (live saved data : List WordSumSymbol) :
    Function.update (wordSumTapes live saved) 0 data = wordSumTapes data saved := by
  funext i
  fin_cases i <;> rfl

private theorem wordSumUpdateSaved (live saved data : List WordSumSymbol) :
    Function.update (wordSumTapes live saved) 3 data = wordSumTapes live data := by
  funext i
  fin_cases i <;> rfl

private theorem wordSumUnpackOne (head : WordSumSymbol) (live saved : List WordSumSymbol) :
    steinerRawBinaryWordSumMachine.step (wordSumCfg (some .unpack) (head::live) saved) =
      some (wordSumCfg (some .unpack) live (wordSumUnpack head::saved)) := by
  change some (⟨some .unpack,wordSumInitial,
    Function.update (Function.update (wordSumTapes (head::live) saved) 0 live) 3 (wordSumUnpack head::saved)⟩ :
      steinerRawBinaryWordSumMachine.Cfg) = _
  rw [wordSumUpdateLive,wordSumUpdateSaved]
  rfl

private theorem wordSumUnpackEnd (saved : List WordSumSymbol) :
    steinerRawBinaryWordSumMachine.step (wordSumCfg (some .unpack) [] saved) =
      some (wordSumCfg (some .restore) [] saved) := by
  change some (⟨some .restore,wordSumInitial,Function.update (wordSumTapes [] saved) 0 []⟩ : steinerRawBinaryWordSumMachine.Cfg) = _
  rw [wordSumUpdateLive]
  rfl

private theorem wordSumRestoreOne (head : WordSumSymbol) (live saved : List WordSumSymbol) :
    steinerRawBinaryWordSumMachine.step (wordSumCfg (some .restore) live (head::saved)) =
      some (wordSumCfg (some .restore) (head::live) saved) := by
  change some (⟨some .restore,wordSumInitial,
    Function.update (Function.update (wordSumTapes live (head::saved)) 3 saved) 0 (head::live)⟩ :
      steinerRawBinaryWordSumMachine.Cfg) = _
  rw [wordSumUpdateSaved,wordSumUpdateLive]
  rfl

private theorem wordSumRestoreEnd (live : List WordSumSymbol) :
    steinerRawBinaryWordSumMachine.step (wordSumCfg (some .restore) live []) =
      some (wordSumCfg none live []) := by
  change some (⟨none,wordSumInitial,Function.update (wordSumTapes live []) 3 []⟩ : steinerRawBinaryWordSumMachine.Cfg) = _
  rw [wordSumUpdateSaved]
  rfl

private abbrev WordSumRun (a b : steinerRawBinaryWordSumMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerRawBinaryWordSumMachine.step a (some b) time

private def wordSumOne {a b : steinerRawBinaryWordSumMachine.Cfg}
    (step : steinerRawBinaryWordSumMachine.step a = some b) : WordSumRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def wordSumThen {a b c : steinerRawBinaryWordSumMachine.Cfg} {x y : ℕ}
    (first : WordSumRun a b x) (later : WordSumRun b c y) : WordSumRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first later

private def wordSumRead (live saved : List WordSumSymbol) :
    WordSumRun (wordSumCfg (some .unpack) live saved)
      (wordSumCfg (some .restore) [] ((live.map wordSumUnpack).reverse++saved)) (live.length+1) := by
  induction live generalizing saved with
  | nil => exact wordSumOne (wordSumUnpackEnd saved)
  | cons head tail ih =>
    have run := wordSumThen (wordSumOne (wordSumUnpackOne head tail saved)) (ih (wordSumUnpack head::saved))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private def wordSumRestore (live saved : List WordSumSymbol) :
    WordSumRun (wordSumCfg (some .restore) live saved)
      (wordSumCfg none (saved.reverse++live) []) (saved.length+1) := by
  induction saved generalizing live with
  | nil => exact wordSumOne (wordSumRestoreEnd live)
  | cons head tail ih =>
    have run := wordSumThen (wordSumOne (wordSumRestoreOne head live tail)) (ih (head::live))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem wordSumHalt (data : List WordSumSymbol) :
    haltList steinerRawBinaryWordSumMachine data = wordSumCfg none data [] := by
  apply congrArg (fun stk : Fin 4 → List WordSumSymbol => (⟨none,wordSumInitial,stk⟩ : steinerRawBinaryWordSumMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem wordSumCallBoundary (data : List WordSumSymbol) (cfg : WordSumAdder.Cfg) (label : WordSumLabel)
    (atLabel : (wordSumTag.returningConfiguration .unpack cfg).l = some label)
    (atRegister : wordSumTag.writeRegister cfg.var = wordSumInitial)
    (tapes : ∀ i, cfg.stk i = if i = 0 then data else []) :
    StackIndexEmbedding.mountedReturn wordSumSlots wordSumTag .unpack (fun _ => []) cfg = wordSumCfg (some label) data [] := by
  rw [StackIndexEmbedding.mountedReturn_singleton wordSumSlots wordSumTag .unpack _ (fun _ => rfl) rfl cfg 0 data
    label _ atLabel atRegister tapes]
  congr 1
  funext i
  fin_cases i <;> rfl

private noncomputable def wordSumRunAdder {input output : List WordSumSymbol} {time : ℕ}
    (run : TM2OutputsInTime WordSumAdder input (some output) time) :
    WordSumRun (initList steinerRawBinaryWordSumMachine input) (wordSumCfg (some .unpack) output []) time := by
  have first := wordSumCallBoundary input (initList WordSumAdder input) wordSumEnter rfl rfl (fun _ => rfl)
  have last := wordSumCallBoundary output (haltList WordSumAdder output) .unpack rfl rfl (fun _ => rfl)
  have child := StackIndexEmbedding.mountedReturn_run wordSumSlots wordSumTag .unpack (fun _ => [])
    (base := WordSumAdder.m) (host := wordSumProgram) (fun _ => rfl) run
  rw [first,last] at child
  have boundary : initList steinerRawBinaryWordSumMachine input = wordSumCfg (some wordSumEnter) input [] := by
    apply congrArg (fun stk : Fin 4 → List WordSumSymbol =>
      (⟨some wordSumEnter,wordSumInitial,stk⟩ : steinerRawBinaryWordSumMachine.Cfg))
    funext i
    fin_cases i <;> rfl
  rw [boundary]
  exact child

private theorem wordSumDecode (word : List Bool) :
    (encodeSteinerRawBinarySum word).map wordSumUnpack = encodeSteinerAlignmentWord word := by
  induction word with
  | nil => rfl
  | cons digit tail ih =>
    change Sum.inl (some digit)::(encodeSteinerRawBinarySum tail).map wordSumUnpack =
      Sum.inl (some digit)::encodeSteinerAlignmentWord tail
    rw [ih]

/-- The exact metered sum is returned as ordinary low-bit-first digits. -/
noncomputable def steinerRawBinaryWordSumMachine_run (request : List Bool × List Bool × Bool) :
    let input := encodeSteinerRawBinaryAddition request
    TM2OutputsInTime steinerRawBinaryWordSumMachine input
      (some (encodeSteinerAlignmentWord (steinerBinaryAdditionAnswer request))) (8*input.length+2) := by
  let I := encodeSteinerRawBinaryAddition request
  let S := steinerBinaryAdditionAnswer request
  let O := encodeSteinerRawBinarySum S
  have add := steinerRawBinaryAdditionMachine_run request
  change TM2OutputsInTime WordSumAdder I (some O)
    (2*request.1.length+4*max request.1.length request.2.1.length+10) at add
  have first := wordSumRunAdder add
  have read := wordSumRead O []
  have restore := wordSumRestore [] ((O.map wordSumUnpack).reverse)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at read restore
  have run := wordSumThen (wordSumThen first read) restore
  have result := wordSumDecode S
  change (O.map wordSumUnpack) = _ at result
  rw [result,← wordSumHalt] at run
  have size : I.length = request.1.length+request.2.1.length+2 := by
    simp only [I,encodeSteinerRawBinaryAddition,encodeSteinerAlignmentOperands,encodeSteinerAlignmentWord,
      List.length_cons,List.length_append,List.length_map]
    omega
  have width : O.length ≤ request.1.length+request.2.1.length+1 := by
    change (encodeSteinerRawBinarySum S).length ≤ _
    unfold encodeSteinerRawBinarySum encodeSteinerBinarySum
    simp only [List.length_map]
    exact (addBinaryWordsWithWork_spec request.1 request.2.1 request.2.2).2.1
  have maxWidth : max request.1.length request.2.1.length ≤ request.1.length+request.2.1.length := by
    apply max_le <;> omega
  have clock : 2*request.1.length+4*max request.1.length request.2.1.length+10+(O.length+1)+(O.length+1) ≤
      8*I.length+2 := by
    rw [size]
    omega
  exact ⟨run.toEvalsTo,run.steps_le_m.trans clock⟩

/-- Both word addition and restoration take linear time in the supplied inputs. -/
noncomputable def steinerRawBinaryWordSumMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerRawBinaryAddition encodeSteinerAlignmentWord steinerBinaryAdditionAnswer where
  tm := steinerRawBinaryWordSumMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*Polynomial.X+Polynomial.C 2
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerRawBinaryWordSumMachine_run request

end OnlineReachabilityPreservers
