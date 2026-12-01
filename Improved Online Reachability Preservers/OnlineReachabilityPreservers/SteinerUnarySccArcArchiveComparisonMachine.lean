import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerUnarySccArcRowsComparisonMachine

/-! Compare two reversed row archives and restore both exactly. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccArcArchiveArc (n : ℕ) := Fin n × Fin n
private abbrev SccArcArchiveSymbol := SteinerGraphSeedStartSymbol
private abbrev SccArcArchiveWord := List SccArcArchiveSymbol
private abbrev SccArcArchiveChild := steinerUnarySccArcRowsComparisonMachine

private instance : DecidableEq SccArcArchiveSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccArcArchiveSymbol := SccArcArchiveChild.Γk₀Fin
private instance : Fintype SccArcArchiveChild.Λ := SccArcArchiveChild.ΛFin
private instance : Fintype SccArcArchiveChild.σ := SccArcArchiveChild.σFin

private inductive SccArcArchiveLabel where
  | copy (left restoring : Bool)
  | compare (state : SccArcArchiveChild.Λ)
  | drain
  | finish
  deriving Fintype

private abbrev SccArcArchiveRegister := Option SccArcArchiveSymbol × SccArcArchiveChild.σ
private abbrev SccArcArchiveCode :=
  StackMachineTag.Program (Fin 14) SccArcArchiveSymbol SccArcArchiveLabel SccArcArchiveRegister
private def sccArcArchiveInitial : SccArcArchiveRegister := (none,SccArcArchiveChild.initialState)
private def sccArcArchiveRecord (value : Option SccArcArchiveSymbol) : SccArcArchiveRegister :=
  (value,SccArcArchiveChild.initialState)

private def sccArcArchiveCopy (left : Bool) : StackWordCopy (Fin 14) SccArcArchiveSymbol SccArcArchiveLabel SccArcArchiveRegister where
  source := if left then 0 else 1
  scratch := 3
  destination := 2
  source_scratch := by cases left <;> decide
  source_destination := by cases left <;> decide
  scratch_destination := by decide
  scan := .copy left false
  restore := .copy left true
  after := if left then some (.compare SccArcArchiveChild.main) else some (.copy true false)
  initial := sccArcArchiveInitial
  record := sccArcArchiveRecord
  read := Prod.fst
  read_record _ := rfl

private def sccArcArchiveCompareSlots : Fin 12 ↪ Fin 14 where
  toFun i := ⟨i.val+2,Nat.add_lt_add_right i.isLt 2⟩
  inj' := by
    intro a b same
    have ranks := congrArg (Fin.val : Fin 14 → ℕ) same
    change a.val+2 = b.val+2 at ranks
    exact Fin.ext (Nat.add_right_cancel ranks)

private def sccArcArchiveCompareTag : StackMachineTag SccArcArchiveSymbol SccArcArchiveSymbol
    SccArcArchiveChild.Λ SccArcArchiveLabel SccArcArchiveChild.σ SccArcArchiveRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccArcArchiveDrain : StackTapeDrain (Fin 4) SccArcArchiveSymbol Unit SccArcArchiveRegister where
  ports := List.finRange 4
  complete i := List.mem_finRange i
  output := 0
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := sccArcArchiveInitial
  record := sccArcArchiveRecord
  read := Prod.fst
  read_record _ := rfl

private def sccArcArchiveDrainSlots : Fin 4 ↪ Fin 14 where
  toFun i := ⟨i.val+4,(Nat.add_lt_add_right i.isLt 4).trans (by decide)⟩
  inj' := by
    intro a b same
    have ranks := congrArg (Fin.val : Fin 14 → ℕ) same
    change a.val+4 = b.val+4 at ranks
    exact Fin.ext (Nat.add_right_cancel ranks)

private def sccArcArchiveDrainTag : StackMachineTag SccArcArchiveSymbol SccArcArchiveSymbol
    Unit SccArcArchiveLabel SccArcArchiveRegister SccArcArchiveRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := fun _ => .drain
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccArcArchiveProgram : SccArcArchiveLabel → SccArcArchiveCode
  | .copy left false => (sccArcArchiveCopy left).scanCode
  | .copy left true => (sccArcArchiveCopy left).restorePart.code
  | .compare state => StackIndexEmbedding.statement sccArcArchiveCompareSlots <|
      sccArcArchiveCompareTag.returningStatement .drain (SccArcArchiveChild.m state)
  | .drain => StackIndexEmbedding.statement sccArcArchiveDrainSlots <|
      sccArcArchiveDrainTag.returningStatement .finish sccArcArchiveDrain.code
  | .finish => pop 4 (fun _ _ => sccArcArchiveInitial) halt

/-- Compare the directed rows stored in reverse on tapes zero and one. -/
abbrev steinerUnarySccArcArchiveComparisonMachine : FinTM2 where
  K := Fin 14
  k₀ := 0
  k₁ := 9
  Γ _ := SccArcArchiveSymbol
  Λ := SccArcArchiveLabel
  σ := SccArcArchiveRegister
  main := .copy false false
  initialState := sccArcArchiveInitial
  m := sccArcArchiveProgram

private abbrev SccArcArchiveHost := steinerUnarySccArcArchiveComparisonMachine
private abbrev SccArcArchiveTapes := Fin 14 → SccArcArchiveWord
private def sccArcArchiveCfg (label : Option SccArcArchiveLabel) (tapes : SccArcArchiveTapes) : SccArcArchiveHost.Cfg :=
  ⟨label,sccArcArchiveInitial,tapes⟩
private abbrev SccArcArchiveRun (first last : SccArcArchiveHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccArcArchiveHost.step first (some last) ticks

private def sccArcArchiveRow {n : ℕ} (arc : SccArcArchiveArc n) : SccArcArchiveWord :=
  encodeSteinerUnaryCutRowStream [arc]
private def sccArcArchiveTapeWords (left right input reply : SccArcArchiveWord) : SccArcArchiveTapes :=
  ![left,right,input,[],[],[],[],[],[],reply,[],[],[],[]]

/-- Use two separately stored complete row archives as the input configuration. -/
def steinerUnarySccArcArchiveComparisonStart (left right : SccArcArchiveWord) :
    steinerUnarySccArcArchiveComparisonMachine.Cfg :=
  sccArcArchiveCfg (some (.copy false false)) (sccArcArchiveTapeWords left right [] [])

/-- Return the comparison flags on tape nine and leave both original archives intact. -/
def steinerUnarySccArcArchiveComparisonHalted (left right reply : SccArcArchiveWord) :
    steinerUnarySccArcArchiveComparisonMachine.Cfg :=
  sccArcArchiveCfg none (sccArcArchiveTapeWords left right [] reply)

private def sccArcArchiveThen {first middle last : SccArcArchiveHost.Cfg} {x y : ℕ}
    (before : SccArcArchiveRun first middle x) (after : SccArcArchiveRun middle last y) :
    SccArcArchiveRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def sccArcArchiveKey (rank : ℕ) : SccArcArchiveWord :=
  List.replicate rank (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]

private theorem sccArcArchiveRow_shape {n : ℕ} (arc : SccArcArchiveArc n) :
    sccArcArchiveRow arc = sccArcArchiveKey arc.1.val++sccArcArchiveKey arc.2.val := by
  simp only [sccArcArchiveRow,encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,
    List.map_replicate,List.map_nil,sccArcArchiveKey,List.append_assoc,List.cons_append,List.nil_append]

private theorem sccArcArchiveFrame_shape {n : ℕ} (left right : SccArcArchiveArc n) :
    encodeSteinerUnarySccArcComparisonFrame left right [] = sccArcArchiveRow left++sccArcArchiveRow right := by
  simp only [encodeSteinerUnarySccArcComparisonFrame,sccArcArchiveRow,encodeSteinerUnaryCutRowStream,
    List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,
    List.map_append,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]

private theorem sccArcArchiveSetInput (left right input reply word : SccArcArchiveWord) :
    Function.update (sccArcArchiveTapeWords left right input reply) 2 word =
      sccArcArchiveTapeWords left right word reply := by
  funext port
  fin_cases port <;> rfl

private def sccArcArchiveCopyRun (left : Bool) (a b input : SccArcArchiveWord) :
    let row := if left then a else b
    SccArcArchiveRun (sccArcArchiveCfg (some (.copy left false)) (sccArcArchiveTapeWords a b input []))
      (sccArcArchiveCfg (sccArcArchiveCopy left).after (sccArcArchiveTapeWords a b (row.reverse++input) []))
      (2*row.length+2) := by
  intro row
  let tapes := sccArcArchiveTapeWords a b input []
  let part := sccArcArchiveCopy left
  have source : tapes part.source = row := by cases left <;> rfl
  have run := part.run (host := sccArcArchiveProgram) rfl rfl row tapes source rfl
  change SccArcArchiveRun (sccArcArchiveCfg (some (.copy left false)) tapes)
    (sccArcArchiveCfg part.after (Function.update tapes 2 (row.reverse++input))) (2*row.length+2) at run
  simp only [tapes,sccArcArchiveSetInput] at run
  exact run

private def sccArcArchiveFrameRun {n : ℕ} (left right : SccArcArchiveArc n) :
    let input := encodeSteinerUnarySccArcComparisonFrame left right []
    let a := (sccArcArchiveRow left).reverse
    let b := (sccArcArchiveRow right).reverse
    SccArcArchiveRun (steinerUnarySccArcArchiveComparisonStart a b)
      (sccArcArchiveCfg (some (.compare SccArcArchiveChild.main)) (sccArcArchiveTapeWords a b input []))
      (2*input.length+4) := by
  intro input a b
  have first := sccArcArchiveCopyRun false a b []
  change SccArcArchiveRun (steinerUnarySccArcArchiveComparisonStart a b)
    (sccArcArchiveCfg (some (.copy true false)) (sccArcArchiveTapeWords a b (b.reverse++[]) []))
    (2*b.length+2) at first
  rw [List.append_nil] at first
  have second := sccArcArchiveCopyRun true a b b.reverse
  change SccArcArchiveRun
    (sccArcArchiveCfg (some (.copy true false)) (sccArcArchiveTapeWords a b b.reverse []))
    (sccArcArchiveCfg (some (.compare SccArcArchiveChild.main))
      (sccArcArchiveTapeWords a b (a.reverse++b.reverse) [])) (2*a.length+2) at second
  have run := sccArcArchiveThen first second
  have frame : a.reverse++b.reverse = input := by
    simp only [a,b,input,sccArcArchiveFrame_shape,List.reverse_reverse]
  rw [frame] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [a,b,input,sccArcArchiveFrame_shape,List.length_reverse,List.length_append]
  omega

private def sccArcArchiveKeys {n : ℕ} (left right : SccArcArchiveArc n) : Fin 4 → SccArcArchiveWord :=
  ![(sccArcArchiveKey left.1.val).reverse,(sccArcArchiveKey left.2.val).reverse,
    (sccArcArchiveKey right.1.val).reverse,(sccArcArchiveKey right.2.val).reverse]

private def sccArcArchiveWithKeys (a b : SccArcArchiveWord) (keys : Fin 4 → SccArcArchiveWord)
    (reply : SccArcArchiveWord) : SccArcArchiveTapes :=
  fun port => if within : 4 ≤ port.val ∧ port.val < 8 then keys ⟨port.val-4,by omega⟩
    else sccArcArchiveTapeWords a b [] reply port

private theorem sccArcArchiveCompareTapeShape (a b : SccArcArchiveWord) (low : Fin 12 → SccArcArchiveWord)
    (expected : SccArcArchiveTapes) (on : ∀ i, low i = expected (sccArcArchiveCompareSlots i))
    (left : expected 0 = a) (right : expected 1 = b) :
    StackIndexEmbedding.tapesAt sccArcArchiveCompareSlots (fun i => (low i).map id)
      (sccArcArchiveTapeWords a b [] []) = expected := by
  funext port
  by_cases mounted : ∃ i, sccArcArchiveCompareSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,on]
  · have outside (i : Fin 12) : sccArcArchiveCompareSlots i ≠ port := fun same => mounted ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    by_cases atLeft : port=0
    · subst port
      exact left.symm
    by_cases atRight : port=1
    · subst port
      exact right.symm
    exfalso
    have notZero : port.val ≠ 0 := fun equal => atLeft (Fin.ext equal)
    have notOne : port.val ≠ 1 := fun equal => atRight (Fin.ext equal)
    have upper := port.isLt
    let i : Fin 12 := ⟨port.val-2,by omega⟩
    apply outside i
    apply Fin.ext
    change port.val-2+2 = port.val
    omega

private noncomputable def sccArcArchiveRunCompare {n : ℕ} (left right : SccArcArchiveArc n) :
    let input := encodeSteinerUnarySccArcComparisonFrame left right []
    let a := (sccArcArchiveRow left).reverse
    let b := (sccArcArchiveRow right).reverse
    let reply := steinerUnarySccArcComparisonReply left right
    SccArcArchiveRun
      (sccArcArchiveCfg (some (.compare SccArcArchiveChild.main)) (sccArcArchiveTapeWords a b input []))
      (sccArcArchiveCfg (some .drain) (sccArcArchiveWithKeys a b (sccArcArchiveKeys left right) reply))
      (steinerUnarySccArcRowsComparisonClock.eval input.length) := by
  intro input a b reply
  let first := initList SccArcArchiveChild input
  let last := steinerUnarySccArcRowsComparisonHalted left right []
  let extra := sccArcArchiveTapeWords a b [] []
  let mount := StackIndexEmbedding.mountedReturn sccArcArchiveCompareSlots sccArcArchiveCompareTag .drain extra
  have native := StackIndexEmbedding.mountedReturn_run sccArcArchiveCompareSlots sccArcArchiveCompareTag
    .drain extra (base := SccArcArchiveChild.m) (host := sccArcArchiveProgram) (fun _ => rfl)
    (steinerUnarySccArcRowsComparisonMachine_run left right [])
  have entered : mount first =
      sccArcArchiveCfg (some (.compare SccArcArchiveChild.main)) (sccArcArchiveTapeWords a b input []) := by
    apply congrArg (sccArcArchiveCfg (some (.compare SccArcArchiveChild.main)))
    apply sccArcArchiveCompareTapeShape a b first.stk _ _ rfl rfl
    intro i
    fin_cases i <;> rfl
  have returned : mount last =
      sccArcArchiveCfg (some .drain) (sccArcArchiveWithKeys a b (sccArcArchiveKeys left right) reply) := by
    apply congrArg (sccArcArchiveCfg (some .drain))
    apply sccArcArchiveCompareTapeShape a b last.stk _ _ rfl rfl
    intro i
    fin_cases i <;> rfl
  change SccArcArchiveRun (mount first) (mount last) (steinerUnarySccArcRowsComparisonClock.eval input.length) at native
  rw [entered,returned] at native
  exact native

private theorem sccArcArchiveDrainTapeShape (a b reply : SccArcArchiveWord) (keys : Fin 4 → SccArcArchiveWord) :
    StackIndexEmbedding.tapesAt sccArcArchiveDrainSlots (fun i => (keys i).map id)
      (sccArcArchiveTapeWords a b [] reply) = sccArcArchiveWithKeys a b keys reply := by
  funext port
  by_cases within : 4 ≤ port.val ∧ port.val < 8
  · let i : Fin 4 := ⟨port.val-4,by omega⟩
    have mapped : sccArcArchiveDrainSlots i = port := by
      apply Fin.ext
      change port.val-4+4 = port.val
      omega
    calc
      _ = keys i := by rw [← mapped,StackIndexEmbedding.tapesAt_image,List.map_id]
      _ = _ := by rw [sccArcArchiveWithKeys,dite_eq_left within]
  · have outside (i : Fin 4) : sccArcArchiveDrainSlots i ≠ port := by
      intro same
      have rank := congrArg (Fin.val : Fin 14 → ℕ) same
      change i.val+4 = port.val at rank
      have upper := i.isLt
      exact within (by omega)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,sccArcArchiveWithKeys,dite_eq_right within]

private theorem sccArcArchiveKeys_mass {n : ℕ} (left right : SccArcArchiveArc n) :
    StackTapeDrain.mass (sccArcArchiveKeys left right) =
      (encodeSteinerUnarySccArcComparisonFrame left right []).length := by
  rw [StackTapeDrain.mass,Fin.sum_univ_four,sccArcArchiveFrame_shape,sccArcArchiveRow_shape,sccArcArchiveRow_shape]
  change (sccArcArchiveKey left.1.val).reverse.length+(sccArcArchiveKey left.2.val).reverse.length+
    (sccArcArchiveKey right.1.val).reverse.length+(sccArcArchiveKey right.2.val).reverse.length = _
  simp only [List.length_reverse,List.length_append]
  omega

private noncomputable def sccArcArchiveEraseRun {n : ℕ} (left right : SccArcArchiveArc n) :
    let a := (sccArcArchiveRow left).reverse
    let b := (sccArcArchiveRow right).reverse
    let reply := steinerUnarySccArcComparisonReply left right
    let size := (encodeSteinerUnarySccArcComparisonFrame left right []).length
    SccArcArchiveRun (sccArcArchiveCfg (some .drain) (sccArcArchiveWithKeys a b (sccArcArchiveKeys left right) reply))
      (steinerUnarySccArcArchiveComparisonHalted a b reply) (size+2) := by
  intro a b reply size
  let keys := sccArcArchiveKeys left right
  let extra := sccArcArchiveTapeWords a b [] reply
  let mark := [steinerGraphSeedEarlyDivider]
  let before : TM2.Cfg (fun _ : Fin 4 => SccArcArchiveSymbol) Unit SccArcArchiveRegister :=
    ⟨some (),sccArcArchiveInitial,keys⟩
  let after : TM2.Cfg (fun _ : Fin 4 => SccArcArchiveSymbol) Unit SccArcArchiveRegister :=
    ⟨none,sccArcArchiveInitial,Function.update (fun _ => []) 0 mark⟩
  let mount := StackIndexEmbedding.mountedReturn sccArcArchiveDrainSlots sccArcArchiveDrainTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccArcArchiveDrainSlots sccArcArchiveDrainTag .finish extra
    (base := fun _ => sccArcArchiveDrain.code) (host := sccArcArchiveProgram)
    (fun _ => rfl) (sccArcArchiveDrain.run (host := fun _ => sccArcArchiveDrain.code) rfl keys)
  have entered : mount before = sccArcArchiveCfg (some .drain) (sccArcArchiveWithKeys a b keys reply) := by
    apply congrArg (sccArcArchiveCfg (some .drain))
    exact sccArcArchiveDrainTapeShape a b reply keys
  have unusedPort : ∀ i, extra (sccArcArchiveDrainSlots i) = [] := by
    intro i
    fin_cases i <;> rfl
  have marker : ∀ i, after.stk i = if i=0 then mark else [] := by
    intro i
    fin_cases i <;> rfl
  have returned : mount after = sccArcArchiveCfg (some .finish) (Function.update extra 4 mark) :=
    StackIndexEmbedding.mountedReturn_singleton sccArcArchiveDrainSlots sccArcArchiveDrainTag
      .finish extra unusedPort rfl after 0 mark .finish sccArcArchiveInitial rfl rfl marker
  change SccArcArchiveRun (mount before) (mount after) (StackTapeDrain.mass keys+1) at native
  rw [entered,returned] at native
  have mass : StackTapeDrain.mass keys = size := sccArcArchiveKeys_mass left right
  rw [mass] at native
  have finish : SccArcArchiveRun (sccArcArchiveCfg (some .finish) (Function.update extra 4 mark))
      (steinerUnarySccArcArchiveComparisonHalted a b reply) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (sccArcArchiveCfg none (Function.update (Function.update extra 4 mark) 4 [])) =
      some (sccArcArchiveCfg none extra)
    rw [Function.update_idem]
    have empty : extra 4 = [] := rfl
    rw [← empty,Function.update_eq_self]
  have complete := sccArcArchiveThen native finish
  exact ⟨complete.toEvalsTo,complete.steps_le_m.trans (by omega)⟩

/-- The copies, comparison, and erasure are linear in the total length of the two archives. -/
noncomputable def steinerUnarySccArcArchiveComparisonClock : Polynomial ℕ :=
  Polynomial.C 11*Polynomial.X+Polynomial.C 19

/-- Compare the directed arcs on the two archived rows and return to clean scratch tapes. -/
noncomputable def steinerUnarySccArcArchiveComparisonMachine_run {n : ℕ} (left right : SccArcArchiveArc n) :
    let a := (encodeSteinerUnaryCutRowStream [left]).reverse
    let b := (encodeSteinerUnaryCutRowStream [right]).reverse
    SccArcArchiveRun (steinerUnarySccArcArchiveComparisonStart a b)
      (steinerUnarySccArcArchiveComparisonHalted a b (steinerUnarySccArcComparisonReply left right))
      (steinerUnarySccArcArchiveComparisonClock.eval (a.length+b.length)) := by
  intro a b
  have frame := sccArcArchiveFrameRun left right
  have compare := sccArcArchiveRunCompare left right
  have erase := sccArcArchiveEraseRun left right
  have both := sccArcArchiveThen (sccArcArchiveThen frame compare) erase
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  simp only [a,b,sccArcArchiveFrame_shape,sccArcArchiveRow,List.length_append,List.length_reverse,
    steinerUnarySccArcArchiveComparisonClock,steinerUnarySccArcRowsComparisonClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
