import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Count supplied directed arc rows while retaining both stack orders. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinArcCountSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinArcCountWord := List ThinArcCountSymbol
private abbrev ThinArcCountPorts := Fin 4

private instance : Fintype ThinArcCountSymbol := steinerUnaryCutRowsMachine.Γk₀Fin
private instance : Inhabited ThinArcCountSymbol := ⟨steinerGraphSeedWordSymbol none⟩
private instance : DecidableEq ThinArcCountSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinArcCountEnd : ThinArcCountSymbol := steinerGraphSeedWordSymbol none
private def thinArcCountTally : ThinArcCountSymbol := steinerGraphSeedWordSymbol (some true)
private def thinArcCountUnary (n : ℕ) : ThinArcCountWord := List.replicate n thinArcCountTally

private inductive ThinArcCountLabel where
  | scan (second : Bool)
  | restore
  deriving Fintype

private abbrev ThinArcCountRegister := Option ThinArcCountSymbol
private abbrev ThinArcCountProgram :=
  StackMachineTag.Program ThinArcCountPorts ThinArcCountSymbol ThinArcCountLabel ThinArcCountRegister

private def thinArcCountRestore : StackPrefixMove ThinArcCountPorts ThinArcCountSymbol ThinArcCountLabel
    ThinArcCountRegister where
  source := 3
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinArcCountNext (phase : ThinArcCountLabel) : ThinArcCountProgram := load (fun _ => none) (goto fun _ => phase)
private def thinArcCountRead (r : ThinArcCountRegister) : ThinArcCountSymbol := r.getD thinArcCountEnd

private def thinArcCountProgram : ThinArcCountLabel → ThinArcCountProgram
  | .scan second => pop 0 (fun _ observed => observed) <|
      branch Option.isSome
        (push 1 thinArcCountRead <| push 3 thinArcCountRead <|
          branch (fun seen => decide (seen=some thinArcCountEnd))
            (if second then push 2 (fun _ => thinArcCountTally) (thinArcCountNext (.scan false))
              else thinArcCountNext (.scan true))
            (thinArcCountNext (.scan second)))
        (thinArcCountNext .restore)
  | .restore => thinArcCountRestore.code

/-- Every second endpoint delimiter contributes one arc. The initial scan
also retains the reversed symbols used by the service input tapes. -/
abbrev steinerUnaryThinArcRowCountMachine : FinTM2 where
  K := ThinArcCountPorts
  k₀ := 0
  k₁ := 2
  Γ _ := ThinArcCountSymbol
  Λ := ThinArcCountLabel
  σ := ThinArcCountRegister
  initialState := none
  main := .scan false
  m := thinArcCountProgram

private abbrev ThinArcCountHost := steinerUnaryThinArcRowCountMachine
private abbrev ThinArcCountRun (first last : ThinArcCountHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinArcCountHost.step first (some last) time

private def thinArcCountTapes (remaining reversed : ThinArcCountWord) (count : ℕ) (scratch : ThinArcCountWord) :
    ThinArcCountPorts → ThinArcCountWord := ![remaining,reversed,thinArcCountUnary count,scratch]
private def thinArcCountCfg (phase : Option ThinArcCountLabel)
    (remaining reversed : ThinArcCountWord) (count : ℕ) (scratch : ThinArcCountWord) : ThinArcCountHost.Cfg :=
  ⟨phase,none,thinArcCountTapes remaining reversed count scratch⟩

def steinerUnaryThinArcRowCountStart (rows : ThinArcCountWord) : ThinArcCountHost.Cfg :=
  thinArcCountCfg (some ThinArcCountHost.main) rows [] 0 []

def steinerUnaryThinArcRowCountHalted (rows : ThinArcCountWord) (count : ℕ) : ThinArcCountHost.Cfg :=
  thinArcCountCfg none rows rows.reverse count []

private def thinArcCountAdvance (state : Bool × ℕ) (symbol : ThinArcCountSymbol) : Bool × ℕ :=
  if symbol = thinArcCountEnd then (!state.1,state.2+if state.1 then 1 else 0) else state

private def thinArcCountOne {first last : ThinArcCountHost.Cfg}
    (step : ThinArcCountHost.step first = some last) : ThinArcCountRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def thinArcCountThen {first middle last : ThinArcCountHost.Cfg} {m n : ℕ}
    (before : ThinArcCountRun first middle m) (after : ThinArcCountRun middle last n) : ThinArcCountRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinArcCountMove (symbol : ThinArcCountSymbol) (remaining reversed scratch : ThinArcCountWord)
    (second : Bool) (count : ℕ) :
    let next := thinArcCountAdvance (second,count) symbol
    ThinArcCountHost.step (thinArcCountCfg (some (.scan second)) (symbol::remaining) reversed count scratch) =
      some (thinArcCountCfg (some (.scan next.1)) remaining (symbol::reversed) next.2 (symbol::scratch)) := by
  intro next
  let frame := thinArcCountTapes (symbol::remaining) reversed count scratch
  let shared := thinArcCountTapes remaining (symbol::reversed) count (symbol::scratch)
  have source : frame 0 = symbol::remaining := rfl
  have output : Function.update frame 0 remaining 1 = reversed := rfl
  have temporary : Function.update (Function.update frame 0 remaining) 1 (symbol::reversed) 3 = scratch := rfl
  have copied : Function.update (Function.update (Function.update frame 0 remaining) 1 (symbol::reversed)) 3
      (symbol::scratch) = shared := by
    funext port
    fin_cases port <;> rfl
  have paid : Function.update shared 2 (thinArcCountTally::thinArcCountUnary count) =
      thinArcCountTapes remaining (symbol::reversed) (count+1) (symbol::scratch) := by
    funext port
    fin_cases port <;> rfl
  have tally : shared 2 = thinArcCountUnary count := rfl
  change some (TM2.stepAux (thinArcCountProgram (.scan second)) none frame) = _
  simp only [thinArcCountProgram,TM2.stepAux,source,List.head?_cons,List.tail_cons,
    Option.isSome_some,Bool.cond_true,thinArcCountRead,Option.getD_some,output,temporary,copied]
  by_cases delimiter : symbol = thinArcCountEnd
  · subst symbol
    cases second <;> simp [thinArcCountAdvance,next,thinArcCountNext,TM2.stepAux,tally,paid,thinArcCountCfg,shared] <;> rfl
  · have different : some symbol ≠ some thinArcCountEnd := fun h => delimiter (Option.some.inj h)
    simp [different,thinArcCountAdvance,next,delimiter,thinArcCountNext,TM2.stepAux,thinArcCountCfg,shared]
    rfl

private def thinArcCountScan (word reversed scratch : ThinArcCountWord) (state : Bool × ℕ) :
    ThinArcCountRun (thinArcCountCfg (some (.scan state.1)) word reversed state.2 scratch)
      (thinArcCountCfg (some .restore) [] (word.reverse++reversed)
        (word.foldl thinArcCountAdvance state).2 (word.reverse++scratch)) (word.length+1) := by
  induction word generalizing reversed scratch state with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.foldl_nil,List.length_nil,Nat.zero_add]
    apply thinArcCountOne
    let frame := thinArcCountTapes [] reversed state.2 scratch
    have source : frame 0 = [] := rfl
    have same : Function.update frame 0 [] = frame := by
      rw [← source,Function.update_eq_self]
    change some (TM2.stepAux (thinArcCountProgram (.scan state.1)) none frame)=_
    simp only [thinArcCountProgram,TM2.stepAux,source,List.head?_nil,List.tail_nil,
      Option.isSome_none,Bool.cond_false,thinArcCountNext,same]
    rfl
  | cons symbol remaining ih =>
    have first := thinArcCountOne (thinArcCountMove symbol remaining reversed scratch state.1 state.2)
    have rest := ih (symbol::reversed) (symbol::scratch) (thinArcCountAdvance state symbol)
    have joined := thinArcCountThen first rest
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons,
      List.length_cons,Nat.add_comm 1] using joined

private theorem thinArcCountUnaryFold (n : ℕ) (state : Bool × ℕ) :
    (thinArcCountUnary n).foldl thinArcCountAdvance state = state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have different : thinArcCountTally ≠ thinArcCountEnd := by decide
    simp only [thinArcCountUnary,List.replicate_succ,List.foldl_cons,thinArcCountAdvance,ite_eq_right different]
    exact ih

private theorem thinArcCountWordFold {n : ℕ} (rows : List (Fin n × Fin n)) (count : ℕ) :
    (encodeSteinerUnaryCutRowStream rows).foldl thinArcCountAdvance (false,count) = (false,count+rows.length) := by
  induction rows generalizing count with
  | nil => rfl
  | cons row rest ih =>
    have word : encodeSteinerUnaryCutRowStream (row::rest) =
        thinArcCountUnary row.1.val++thinArcCountEnd::
          (thinArcCountUnary row.2.val++thinArcCountEnd::encodeSteinerUnaryCutRowStream rest) := by
      rw [encodeSteinerUnaryCutRowStream,List.map_cons]
      change ((encodeSteinerUnaryArcRows ((row.1.val,row.2.val)::rest.map steinerUnaryArcValues)).map
        steinerGraphSeedWordSymbol)=_
      rw [encodeSteinerUnaryArcRows_cons]
      simp only [List.map_append,List.map_cons,List.map_replicate]
      rfl
    rw [word,List.foldl_append,thinArcCountUnaryFold,List.foldl_cons]
    change (thinArcCountUnary row.2.val++thinArcCountEnd::encodeSteinerUnaryCutRowStream rest).foldl
      thinArcCountAdvance (true,count) = _
    rw [List.foldl_append,thinArcCountUnaryFold,List.foldl_cons]
    change (encodeSteinerUnaryCutRowStream rest).foldl thinArcCountAdvance (false,count+1) = _
    rw [ih]
    congr 1
    simp only [List.length_cons]
    omega

/-- The machine returns the original rows, their byte reversal, and their
exact unary count. It uses two scans, irrespective of endpoint values. -/
noncomputable def steinerUnaryThinArcRowCountMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let word := encodeSteinerUnaryCutRowStream rows
    ThinArcCountRun (steinerUnaryThinArcRowCountStart word) (steinerUnaryThinArcRowCountHalted word rows.length)
      (2*word.length+2) := by
  intro word
  have scanned := thinArcCountScan word [] [] (false,0)
  rw [show word.foldl thinArcCountAdvance (false,0)=(false,rows.length) by
    simpa only [word,Nat.zero_add] using thinArcCountWordFold rows 0] at scanned
  simp only [List.append_nil] at scanned
  let frame := thinArcCountTapes [] word.reverse rows.length word.reverse
  have restored := thinArcCountRestore.runAll (host := thinArcCountProgram) rfl word.reverse frame rfl rfl
  have finalTapes : thinArcCountRestore.afterTapes word.reverse [] frame =
      thinArcCountTapes word word.reverse rows.length [] := by
    change Function.update (Function.update frame 0 ([]++word.reverse.reverse++[])) 3 [] = _
    rw [List.reverse_reverse,List.nil_append,List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [finalTapes,List.length_reverse] at restored
  have finish : ThinArcCountRun (thinArcCountCfg (some .restore) [] word.reverse rows.length word.reverse)
      (steinerUnaryThinArcRowCountHalted word rows.length) (word.length+1) := restored
  have all := thinArcCountThen scanned finish
  have time : word.length+1+(word.length+1)=2*word.length+2 := by omega
  simpa only [steinerUnaryThinArcRowCountStart,time] using all

end OnlineReachabilityPreservers
