import OnlineReachabilityPreservers.SteinerUnarySccProjectionStreamMachine

/-! Filter one original/projected arc record by its two component labels. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccCrossingSymbol := SteinerGraphSeedStartSymbol
private abbrev SccCrossingWord := List SccCrossingSymbol
private abbrev SccCrossingRecord (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
private def sccCrossingTally : SccCrossingSymbol := steinerGraphSeedWordSymbol (some true)
private def sccCrossingEnd : SccCrossingSymbol := steinerGraphSeedWordSymbol none
private def sccCrossingKey (rank : ℕ) : SccCrossingWord := List.replicate rank sccCrossingTally++[sccCrossingEnd]

/-- One original/projected record precedes the untouched following word. -/
def encodeSteinerUnarySccCrossingRow {n : ℕ} (row : SccCrossingRecord n)
    (following : SccCrossingWord) : SccCrossingWord :=
  encodeSteinerUnarySccProjectionRecords [row]++following

/-- A crossing keeps both original and projected endpoints. A same-component record contributes nothing. -/
def steinerUnarySccCrossingRowAnswer {n : ℕ} (row : SccCrossingRecord n) : SccCrossingWord :=
  if row.2.1 ≠ row.2.2 then encodeSteinerUnarySccProjectionRecords [row] else []

private theorem sccCrossingRowShape {n : ℕ} (row : SccCrossingRecord n) :
    encodeSteinerUnarySccProjectionRecords [row] =
      sccCrossingKey row.1.1.val++(sccCrossingKey row.1.2.val++
        (sccCrossingKey row.2.1.val++sccCrossingKey row.2.2.val)) := by
  obtain ⟨⟨u,v⟩,⟨s,t⟩⟩ := row
  simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,List.map_nil,
    sccCrossingKey,sccCrossingEnd,sccCrossingTally,List.append_assoc,List.cons_append]
  rfl

private theorem sccCrossingKeyReverse (rank : ℕ) :
    (sccCrossingKey rank).reverse = sccCrossingEnd::List.replicate rank sccCrossingTally := by
  simp [sccCrossingKey,List.reverse_append]

private theorem sccCrossingKeyReverseStep (rank : ℕ) (saved : SccCrossingWord) :
    (sccCrossingKey rank).reverse++sccCrossingTally::saved = (sccCrossingKey (rank+1)).reverse++saved := by
  have shape : sccCrossingKey (rank+1) = sccCrossingTally::sccCrossingKey rank := rfl
  rw [shape,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem sccCrossingKeyLength (rank : ℕ) : (sccCrossingKey rank).length = rank+1 := by
  simp [sccCrossingKey]

private instance : DecidableEq SccCrossingSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccCrossingSymbol := steinerUnarySccProjectionStreamMachine.Γk₀Fin

private inductive SccCrossingLabel where
  | original (target : Bool)
  | count
  | compare (exceeded : Bool)
  | drain (different : Bool)
  | keep
  | discard
  deriving Fintype

private abbrev SccCrossingRegister := Option SccCrossingSymbol
private abbrev SccCrossingCode := StackMachineTag.Program (Fin 4) SccCrossingSymbol SccCrossingLabel SccCrossingRegister

private def sccCrossingNext (label : SccCrossingLabel) : SccCrossingCode :=
  load (fun _ => none) (goto fun _ => label)

private def sccCrossingOriginal (target : Bool) :
    StackPrefixMove (Fin 4) SccCrossingSymbol SccCrossingLabel SccCrossingRegister where
  source := 0
  destination := 2
  apart := by decide
  delimiter := some sccCrossingEnd
  insert := [sccCrossingEnd]
  again := .original target
  after := some (if target then .count else .original true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccCrossingKeep :
    StackPrefixMove (Fin 4) SccCrossingSymbol SccCrossingLabel SccCrossingRegister where
  source := 2
  destination := 1
  apart := by decide
  delimiter := none
  insert := []
  again := .keep
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccCrossingProgram : SccCrossingLabel → SccCrossingCode
  | .original target => (sccCrossingOriginal target).code
  | .count => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some sccCrossingTally))
        (push 2 (fun _ => sccCrossingTally) <|
          push 3 (fun _ => sccCrossingTally) (sccCrossingNext .count))
        (push 2 (fun _ => sccCrossingEnd) (sccCrossingNext (.compare false)))
  | .compare exceeded => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some sccCrossingTally))
        (push 2 (fun _ => sccCrossingTally) <|
          pop 3 (fun _ => id) <|
            branch (fun seen => exceeded || seen.isNone)
              (sccCrossingNext (.compare true)) (sccCrossingNext (.compare false)))
        (push 2 (fun _ => sccCrossingEnd) (sccCrossingNext (.drain exceeded)))
  | .drain different => pop 3 (fun _ => id) <|
      branch Option.isSome (sccCrossingNext (.drain true))
        (sccCrossingNext (if different then .keep else .discard))
  | .keep => sccCrossingKeep.code
  | .discard => pop 2 (fun _ => id) <|
      branch Option.isSome (sccCrossingNext .discard) (load (fun _ => none) halt)

/-- Test crossing by unary comparison of the last two fields while retaining the raw record. -/
abbrev steinerUnarySccCrossingRowMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := SccCrossingSymbol
  Λ := SccCrossingLabel
  σ := SccCrossingRegister
  main := .original false
  initialState := none
  m := sccCrossingProgram

private abbrev SccCrossingHost := steinerUnarySccCrossingRowMachine
private abbrev SccCrossingTapes := Fin 4 → SccCrossingWord

private def sccCrossingTapes (input output saved count : SccCrossingWord) : SccCrossingTapes :=
  ![input,output,saved,count]

private def sccCrossingCfg (label : Option SccCrossingLabel) (input output saved : SccCrossingWord)
    (count : ℕ) : SccCrossingHost.Cfg :=
  ⟨label,none,sccCrossingTapes input output saved (List.replicate count sccCrossingTally)⟩

private abbrev SccCrossingRun (first last : SccCrossingHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccCrossingHost.step first (some last) ticks

/-- The unread input stays on tape zero, and the result is on tape one. -/
def steinerUnarySccCrossingRowHalted (following answer : SccCrossingWord) :
    steinerUnarySccCrossingRowMachine.Cfg := sccCrossingCfg none following answer [] 0

private def sccCrossingOne {first last : SccCrossingHost.Cfg} (step : SccCrossingHost.step first = some last) :
    SccCrossingRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccCrossingThen {first middle last : SccCrossingHost.Cfg} {x y : ℕ}
    (before : SccCrossingRun first middle x) (after : SccCrossingRun middle last y) :
    SccCrossingRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccCrossingSetInput (input output saved count value : SccCrossingWord) :
    Function.update (sccCrossingTapes input output saved count) 0 value =
      sccCrossingTapes value output saved count := by
  funext port
  fin_cases port <;> rfl

private theorem sccCrossingSetOutput (input output saved count value : SccCrossingWord) :
    Function.update (sccCrossingTapes input output saved count) 1 value =
      sccCrossingTapes input value saved count := by
  funext port
  fin_cases port <;> rfl

private theorem sccCrossingSetSaved (input output saved count value : SccCrossingWord) :
    Function.update (sccCrossingTapes input output saved count) 2 value =
      sccCrossingTapes input output value count := by
  funext port
  fin_cases port <;> rfl

private theorem sccCrossingSetCount (input output saved count value : SccCrossingWord) :
    Function.update (sccCrossingTapes input output saved count) 3 value =
      sccCrossingTapes input output saved value := by
  funext port
  fin_cases port <;> rfl

private def sccCrossingOriginalRun (target : Bool) (rank : ℕ) (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some (.original target)) (sccCrossingKey rank++suffix) [] saved 0)
      (sccCrossingCfg (some (if target then .count else .original true)) suffix [] ((sccCrossingKey rank).reverse++saved) 0)
      (rank+1) := by
  let tapes := sccCrossingTapes (sccCrossingKey rank++suffix) [] saved []
  have shape : tapes (sccCrossingOriginal target).source = List.replicate rank sccCrossingTally++(sccCrossingEnd::suffix) := by
    change sccCrossingKey rank++suffix = _
    simp only [sccCrossingKey,List.append_assoc,List.singleton_append]
  have run := (sccCrossingOriginal target).runUnary (host := sccCrossingProgram) rfl sccCrossingTally rank
    (sccCrossingEnd::suffix) tapes shape rfl rfl
  change SccCrossingRun (sccCrossingCfg (some (.original target)) (sccCrossingKey rank++suffix) [] saved 0)
    ⟨some (if target then .count else .original true),none,Function.update (Function.update tapes 2
      ([sccCrossingEnd]++(List.replicate rank sccCrossingTally).reverse++saved)) 0 suffix⟩ (rank+1) at run
  simp only [tapes,sccCrossingSetSaved,sccCrossingSetInput,List.reverse_replicate,List.singleton_append] at run
  rw [sccCrossingKeyReverse]
  exact run

private def sccCrossingCountRun (rank count : ℕ) (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some .count) (sccCrossingKey rank++suffix) [] saved count)
      (sccCrossingCfg (some (.compare false)) suffix [] ((sccCrossingKey rank).reverse++saved) (rank+count))
      (rank+1) := by
  induction rank generalizing count saved with
  | zero =>
    change SccCrossingRun (sccCrossingCfg (some .count) (sccCrossingEnd::suffix) [] saved count)
      (sccCrossingCfg (some (.compare false)) suffix [] (sccCrossingEnd::saved) (0+count)) 1
    rw [Nat.zero_add]
    apply sccCrossingOne
    let tapes := sccCrossingTapes (sccCrossingEnd::suffix) [] saved (List.replicate count sccCrossingTally)
    change some (⟨some (.compare false),none,Function.update (Function.update tapes 0 suffix)
      2 (sccCrossingEnd::saved)⟩ : SccCrossingHost.Cfg) = _
    simp only [tapes,sccCrossingSetInput,sccCrossingSetSaved,sccCrossingCfg]
    rfl
  | succ rank induction =>
    let rest := sccCrossingKey rank++suffix
    have tick : SccCrossingRun (sccCrossingCfg (some .count) (sccCrossingTally::rest) [] saved count)
        (sccCrossingCfg (some .count) rest [] (sccCrossingTally::saved) (count+1)) 1 := by
      apply sccCrossingOne
      let tapes := sccCrossingTapes (sccCrossingTally::rest) [] saved (List.replicate count sccCrossingTally)
      change some (⟨some .count,none,Function.update (Function.update (Function.update tapes 0 rest)
        2 (sccCrossingTally::saved)) 3 (sccCrossingTally::List.replicate count sccCrossingTally)⟩ :
        SccCrossingHost.Cfg) = _
      simp only [tapes,sccCrossingSetInput,sccCrossingSetSaved,sccCrossingSetCount,sccCrossingCfg]
      rfl
    have run := sccCrossingThen tick (induction (count+1) (sccCrossingTally::saved))
    rw [sccCrossingKeyReverseStep] at run
    have tallyCount : rank+(count+1) = rank+1+count := by omega
    rw [tallyCount] at run
    change SccCrossingRun (sccCrossingCfg (some .count) (sccCrossingTally::rest) [] saved count)
      (sccCrossingCfg (some (.compare false)) suffix [] ((sccCrossingKey (rank+1)).reverse++saved) (rank+1+count))
      (rank+1+1)
    simpa only [Nat.add_comm 1] using run

private def sccCrossingCompareRun (rank count : ℕ) (exceeded : Bool) (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some (.compare exceeded)) (sccCrossingKey rank++suffix) [] saved count)
      (sccCrossingCfg (some (.drain (exceeded || decide (count<rank)))) suffix []
        ((sccCrossingKey rank).reverse++saved) (count-rank)) (rank+1) := by
  induction rank generalizing count exceeded saved with
  | zero =>
    simp only [Nat.not_lt_zero,decide_false,Bool.or_false,Nat.sub_zero]
    change SccCrossingRun (sccCrossingCfg (some (.compare exceeded)) (sccCrossingEnd::suffix) [] saved count)
      (sccCrossingCfg (some (.drain exceeded)) suffix [] (sccCrossingEnd::saved) count) 1
    apply sccCrossingOne
    let tapes := sccCrossingTapes (sccCrossingEnd::suffix) [] saved (List.replicate count sccCrossingTally)
    change some (⟨some (.drain exceeded),none,Function.update (Function.update tapes 0 suffix)
      2 (sccCrossingEnd::saved)⟩ : SccCrossingHost.Cfg) = _
    simp only [tapes,sccCrossingSetInput,sccCrossingSetSaved,sccCrossingCfg]
    rfl
  | succ rank induction =>
    let rest := sccCrossingKey rank++suffix
    have tick : SccCrossingRun (sccCrossingCfg (some (.compare exceeded)) (sccCrossingTally::rest) [] saved count)
        (sccCrossingCfg (some (.compare (exceeded || decide (count=0)))) rest [] (sccCrossingTally::saved) (count-1)) 1 := by
      apply sccCrossingOne
      cases count with
      | zero =>
        simp only [Nat.zero_sub,decide_true,Bool.or_true]
        let tapes := sccCrossingTapes (sccCrossingTally::rest) [] saved []
        cases exceeded <;>
          change some (⟨some (.compare true),none,Function.update (Function.update (Function.update tapes 0 rest)
            2 (sccCrossingTally::saved)) 3 []⟩ : SccCrossingHost.Cfg) = _ <;>
          simp only [tapes,sccCrossingSetInput,sccCrossingSetSaved,sccCrossingSetCount,sccCrossingCfg] <;> rfl
      | succ count =>
        let tapes := sccCrossingTapes (sccCrossingTally::rest) [] saved
          (sccCrossingTally::List.replicate count sccCrossingTally)
        cases exceeded <;>
          change some (⟨some (.compare _),none,Function.update (Function.update (Function.update tapes 0 rest)
            2 (sccCrossingTally::saved)) 3 (List.replicate count sccCrossingTally)⟩ : SccCrossingHost.Cfg) = _ <;>
          simp only [tapes,sccCrossingSetInput,sccCrossingSetSaved,sccCrossingSetCount,sccCrossingCfg] <;> rfl
    have run := sccCrossingThen tick (induction (count-1) (exceeded || decide (count=0)) (sccCrossingTally::saved))
    rw [sccCrossingKeyReverseStep] at run
    have flag : ((exceeded || decide (count=0)) || decide (count-1<rank)) =
        (exceeded || decide (count<rank+1)) := by
      cases count with
      | zero => simp only [decide_true,Bool.or_true,Bool.true_or,Nat.zero_lt_succ]
      | succ count => simp only [Nat.succ_ne_zero,decide_false,Bool.or_false,Nat.succ_sub_one,Nat.succ_lt_succ_iff]
    have remaining : count-1-rank = count-(rank+1) := by omega
    rw [flag,remaining] at run
    change SccCrossingRun (sccCrossingCfg (some (.compare exceeded)) (sccCrossingTally::rest) [] saved count)
      (sccCrossingCfg (some (.drain (exceeded || decide (count<rank+1)))) suffix []
        ((sccCrossingKey (rank+1)).reverse++saved) (count-(rank+1))) (rank+1+1)
    simpa only [Nat.add_comm 1] using run

private def sccCrossingDrainRun (count : ℕ) (different : Bool) (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some (.drain different)) suffix [] saved count)
      (sccCrossingCfg (some (if different || decide (0<count) then .keep else .discard)) suffix [] saved 0)
      (count+1) := by
  induction count generalizing different with
  | zero =>
    simp only [lt_self_iff_false,decide_false,Bool.or_false]
    apply sccCrossingOne
    let tapes := sccCrossingTapes suffix [] saved []
    change some (⟨some (if different then .keep else .discard),none,
      Function.update tapes 3 []⟩ : SccCrossingHost.Cfg) = _
    simp only [tapes,sccCrossingSetCount,sccCrossingCfg]
    rfl
  | succ count induction =>
    have tick : SccCrossingRun (sccCrossingCfg (some (.drain different)) suffix [] saved (count+1))
        (sccCrossingCfg (some (.drain true)) suffix [] saved count) 1 := by
      apply sccCrossingOne
      let tapes := sccCrossingTapes suffix [] saved (sccCrossingTally::List.replicate count sccCrossingTally)
      change some (⟨some (.drain true),none,Function.update tapes 3
        (List.replicate count sccCrossingTally)⟩ : SccCrossingHost.Cfg) = _
      simp only [tapes,sccCrossingSetCount,sccCrossingCfg]
      rfl
    have run := sccCrossingThen tick (induction true)
    simpa only [Nat.zero_lt_succ,decide_true,Bool.or_true,Bool.true_or,Nat.add_comm 1,ite_true] using run

private def sccCrossingDiscardRun (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some .discard) suffix [] saved 0)
      (steinerUnarySccCrossingRowHalted suffix []) (saved.length+1) := by
  induction saved with
  | nil =>
    apply sccCrossingOne
    change some (⟨none,none,Function.update (sccCrossingTapes suffix [] [] []) 2 []⟩ : SccCrossingHost.Cfg) = _
    simp only [sccCrossingSetSaved,steinerUnarySccCrossingRowHalted,sccCrossingCfg]
    rfl
  | cons first rest induction =>
    have tick : SccCrossingRun (sccCrossingCfg (some .discard) suffix [] (first::rest) 0)
        (sccCrossingCfg (some .discard) suffix [] rest 0) 1 := by
      apply sccCrossingOne
      change some (⟨some .discard,none,
        Function.update (sccCrossingTapes suffix [] (first::rest) []) 2 rest⟩ : SccCrossingHost.Cfg) = _
      simp only [sccCrossingSetSaved,sccCrossingCfg]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using sccCrossingThen tick induction

private def sccCrossingFinish (keep : Bool) (suffix saved : SccCrossingWord) :
    SccCrossingRun (sccCrossingCfg (some (if keep then .keep else .discard)) suffix [] saved 0)
      (steinerUnarySccCrossingRowHalted suffix (if keep then saved.reverse else [])) (saved.length+1) := by
  cases keep with
  | false => exact sccCrossingDiscardRun suffix saved
  | true =>
    let tapes := sccCrossingTapes suffix [] saved []
    have run := sccCrossingKeep.runAll (host := sccCrossingProgram) rfl saved tapes rfl rfl
    change SccCrossingRun (sccCrossingCfg (some .keep) suffix [] saved 0)
      ⟨none,none,Function.update (Function.update tapes 1 ([]++saved.reverse++[])) 2 []⟩ (saved.length+1) at run
    simpa only [tapes,List.nil_append,List.append_nil,sccCrossingSetOutput,sccCrossingSetSaved,
      steinerUnarySccCrossingRowHalted,sccCrossingCfg,List.replicate_zero,ite_true] using run

/-- Reading one four-field record, comparing its projected ranks, and returning its bytes takes linear time. -/
noncomputable def steinerUnarySccCrossingRowClock : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C 2

set_option maxHeartbeats 1100000 in
/-- The crossing test reads exactly one record. The complete unread suffix stays in place. -/
def steinerUnarySccCrossingRowMachine_run {n : ℕ} (row : SccCrossingRecord n) (suffix : SccCrossingWord) :
    let input := encodeSteinerUnarySccCrossingRow row suffix
    let size := (encodeSteinerUnarySccCrossingRow row []).length
    SccCrossingRun (initList steinerUnarySccCrossingRowMachine input)
      (steinerUnarySccCrossingRowHalted suffix (steinerUnarySccCrossingRowAnswer row))
      (steinerUnarySccCrossingRowClock.eval size) := by
  intro input size
  let originalSource := row.1.1.val
  let originalTarget := row.1.2.val
  let left := row.2.1.val
  let right := row.2.2.val
  let word := encodeSteinerUnarySccProjectionRecords [row]
  let rawTarget := (sccCrossingKey originalTarget).reverse++((sccCrossingKey originalSource).reverse++[])
  let counted := (sccCrossingKey left).reverse++rawTarget
  let saved := (sccCrossingKey right).reverse++counted
  have wordShape : word = sccCrossingKey originalSource++(sccCrossingKey originalTarget++
      (sccCrossingKey left++sccCrossingKey right)) := sccCrossingRowShape row
  have inputShape : input = sccCrossingKey originalSource++(sccCrossingKey originalTarget++
      (sccCrossingKey left++(sccCrossingKey right++suffix))) := by
    change word++suffix = _
    rw [wordShape]
    simp only [List.append_assoc]
  have initial : initList SccCrossingHost input = sccCrossingCfg (some (.original false)) input [] [] 0 := by
    apply congrArg (fun tapes : SccCrossingTapes => (⟨some (.original false),none,tapes⟩ : SccCrossingHost.Cfg))
    funext port
    fin_cases port <;> rfl
  have first := sccCrossingOriginalRun false originalSource
    (sccCrossingKey originalTarget++(sccCrossingKey left++(sccCrossingKey right++suffix))) []
  have second := sccCrossingOriginalRun true originalTarget
    (sccCrossingKey left++(sccCrossingKey right++suffix)) ((sccCrossingKey originalSource).reverse++[])
  have count := sccCrossingCountRun left 0 (sccCrossingKey right++suffix) rawTarget
  have compared := sccCrossingCompareRun right left false suffix counted
  have drained := sccCrossingDrainRun (left-right) (false || decide (left<right)) suffix saved
  have flags : ((false || decide (left<right)) || decide (0<left-right)) = decide (row.2.1 ≠ row.2.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,ne_eq,Fin.ext_iff]
    change left<right ∨ 0<left-right ↔ ¬ left=right
    omega
  rw [flags] at drained
  have record : saved = word.reverse := by
    rw [wordShape]
    simp only [saved,counted,rawTarget,List.reverse_append,List.append_nil,List.append_assoc]
  have finish := sccCrossingFinish (decide (row.2.1 ≠ row.2.2)) suffix saved
  have answer : (if decide (row.2.1 ≠ row.2.2) then saved.reverse else []) = steinerUnarySccCrossingRowAnswer row := by
    rw [record,List.reverse_reverse]
    simp only [steinerUnarySccCrossingRowAnswer,decide_eq_true_eq,word]
  rw [answer] at finish
  have parsed := sccCrossingThen (sccCrossingThen first second) (sccCrossingThen count compared)
  have finished := sccCrossingThen drained finish
  have run := sccCrossingThen parsed finished
  rw [← inputShape,← initial] at run
  have sizeEq : size = originalSource+originalTarget+left+right+4 := by
    change (word++[]).length = _
    rw [List.append_nil,wordShape]
    simp only [List.length_append,sccCrossingKeyLength]
    omega
  have savedSize : saved.length = size := by
    rw [record,List.length_reverse]
    simp only [size,encodeSteinerUnarySccCrossingRow,List.append_nil,word]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccCrossingRowClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
