import OnlineReachabilityPreservers.SteinerUnarySccRankComparisonMachine

/-! Compare two directed arcs in the lexicographic order used by the SCC lift. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccArcComparisonSymbol := SteinerGraphSeedStartSymbol
private abbrev SccArcComparisonWord := List SccArcComparisonSymbol
private abbrev SccArcComparisonChild := steinerUnarySccRankComparisonMachine
private def sccArcComparisonFlag (value : Bool) : SccArcComparisonSymbol :=
  steinerGraphSeedWordSymbol (some value)

/-- Compare both source ranks, then both target ranks, before the following word. -/
def encodeSteinerUnarySccArcComparison {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcComparisonWord) :
    SccArcComparisonWord :=
  encodeSteinerUnarySccRankComparison left.1.val right.1.val
    (encodeSteinerUnarySccRankComparison left.2.val right.2.val suffix)

/-- The first flag is strict lexicographic order, and the second is exact directed equality. -/
def steinerUnarySccArcComparisonReply {n : ℕ} (left right : Fin n × Fin n) : SccArcComparisonWord :=
  [sccArcComparisonFlag (decide (toLex left < toLex right)),sccArcComparisonFlag (decide (left=right))]

private def sccArcComparisonCombine (lessSource equalSource lessTarget equalTarget : Bool) : SccArcComparisonWord :=
  [sccArcComparisonFlag (lessSource || (equalSource && lessTarget)),sccArcComparisonFlag (equalSource && equalTarget)]

private theorem sccArcComparisonCombine_exact {n : ℕ} (left right : Fin n × Fin n) :
    sccArcComparisonCombine (decide (left.1.val<right.1.val)) (decide (left.1.val=right.1.val))
      (decide (left.2.val<right.2.val)) (decide (left.2.val=right.2.val)) =
        steinerUnarySccArcComparisonReply left right := by
  have order : (decide (left.1.val<right.1.val) || (decide (left.1.val=right.1.val) &&
      decide (left.2.val<right.2.val))) = decide (toLex left < toLex right) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Prod.Lex.toLex_lt_toLex,Fin.ext_iff]
    rfl
  have equality : (decide (left.1.val=right.1.val) && decide (left.2.val=right.2.val)) = decide (left=right) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff,Fin.ext_iff]
  simp only [sccArcComparisonCombine,steinerUnarySccArcComparisonReply,order,equality]

private instance : DecidableEq SccArcComparisonSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccArcComparisonSymbol := SccArcComparisonChild.Γk₀Fin
private instance : Fintype SccArcComparisonChild.Λ := SccArcComparisonChild.ΛFin
private instance : Fintype SccArcComparisonChild.σ := SccArcComparisonChild.σFin

private inductive SccArcComparisonLabel where
  | compare (sources : Bool) (state : SccArcComparisonChild.Λ)
  | stash
  | finish
  deriving Fintype

private structure SccArcComparisonRegister where
  child : SccArcComparisonChild.σ
  seen : Option SccArcComparisonSymbol := none
  lessSource : Bool := false
  equalSource : Bool := false
  lessTarget : Bool := false
  equalTarget : Bool := false
  deriving Fintype

private abbrev SccArcComparisonCode :=
  StackMachineTag.Program (Fin 6) SccArcComparisonSymbol SccArcComparisonLabel SccArcComparisonRegister
private def sccArcComparisonInitial : SccArcComparisonRegister := {child := SccArcComparisonChild.initialState}

private def sccArcComparisonSlots : Fin 5 ↪ Fin 6 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) same)

private def sccArcComparisonTag (sources : Bool) : StackMachineTag SccArcComparisonSymbol SccArcComparisonSymbol
    SccArcComparisonChild.Λ SccArcComparisonLabel SccArcComparisonChild.σ SccArcComparisonRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := {child := r}
  readRegister := SccArcComparisonRegister.child
  writeLabel := .compare sources
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccArcComparisonStash :
    StackPrefixMove (Fin 6) SccArcComparisonSymbol SccArcComparisonLabel SccArcComparisonRegister where
  source := 1
  destination := 5
  apart := by decide
  delimiter := none
  insert := []
  again := .stash
  after := some (.compare false SccArcComparisonChild.main)
  initial := sccArcComparisonInitial
  record := fun seen => {sccArcComparisonInitial with seen := seen}
  read := SccArcComparisonRegister.seen
  read_record _ := rfl

private def sccArcComparisonReadFlag (read : Option SccArcComparisonSymbol) : Bool :=
  decide (read = some (sccArcComparisonFlag true))

private def sccArcComparisonFinish : SccArcComparisonCode :=
  pop 5 (fun r seen => {r with equalSource := sccArcComparisonReadFlag seen}) <|
  pop 5 (fun r seen => {r with lessSource := sccArcComparisonReadFlag seen}) <|
  pop 1 (fun r seen => {r with lessTarget := sccArcComparisonReadFlag seen}) <|
  pop 1 (fun r seen => {r with equalTarget := sccArcComparisonReadFlag seen}) <|
  push 1 (fun r => sccArcComparisonFlag (r.equalSource && r.equalTarget)) <|
  push 1 (fun r => sccArcComparisonFlag (r.lessSource || (r.equalSource && r.lessTarget))) <|
  load (fun _ => sccArcComparisonInitial) halt

private def sccArcComparisonReturn (sources : Bool) : SccArcComparisonLabel := if sources then .stash else .finish

private def sccArcComparisonProgram : SccArcComparisonLabel → SccArcComparisonCode
  | .compare sources state => StackIndexEmbedding.statement sccArcComparisonSlots
      ((sccArcComparisonTag sources).returningStatement (sccArcComparisonReturn sources) (SccArcComparisonChild.m state))
  | .stash => sccArcComparisonStash.code
  | .finish => sccArcComparisonFinish

/-- Two exact native rank comparisons give the directed lexicographic result. -/
abbrev steinerUnarySccArcComparisonMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 1
  Γ _ := SccArcComparisonSymbol
  Λ := SccArcComparisonLabel
  σ := SccArcComparisonRegister
  main := .compare true SccArcComparisonChild.main
  initialState := sccArcComparisonInitial
  m := sccArcComparisonProgram

private abbrev SccArcComparisonHost := steinerUnarySccArcComparisonMachine
private abbrev SccArcComparisonTapes := Fin 6 → SccArcComparisonWord
private def sccArcComparisonTapes (input reply saved : SccArcComparisonWord) : SccArcComparisonTapes :=
  ![input,reply,[],[],[],saved]
private def sccArcComparisonCfg (label : Option SccArcComparisonLabel) (input reply saved : SccArcComparisonWord) :
    SccArcComparisonHost.Cfg :=
  ⟨label,sccArcComparisonInitial,sccArcComparisonTapes input reply saved⟩

private abbrev SccArcComparisonRun (first last : SccArcComparisonHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccArcComparisonHost.step first (some last) ticks

/-- Return the directed comparison flags on tape one, with the following word on tape zero. -/
def steinerUnarySccArcComparisonHalted (suffix flags : SccArcComparisonWord) :
    steinerUnarySccArcComparisonMachine.Cfg :=
  sccArcComparisonCfg none suffix flags []

private def sccArcComparisonOne {first last : SccArcComparisonHost.Cfg}
    (step : SccArcComparisonHost.step first = some last) : SccArcComparisonRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccArcComparisonThen {first middle last : SccArcComparisonHost.Cfg} {x y : ℕ}
    (before : SccArcComparisonRun first middle x) (after : SccArcComparisonRun middle last y) :
    SccArcComparisonRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccArcComparisonSetReply (input reply saved word : SccArcComparisonWord) :
    Function.update (sccArcComparisonTapes input reply saved) 1 word =
      sccArcComparisonTapes input word saved := by
  funext i
  fin_cases i <;> rfl

private theorem sccArcComparisonSetSaved (input reply saved word : SccArcComparisonWord) :
    Function.update (sccArcComparisonTapes input reply saved) 5 word =
      sccArcComparisonTapes input reply word := by
  funext i
  fin_cases i <;> rfl

private theorem sccArcComparisonMountedTapes (input reply saved : SccArcComparisonWord)
    (tapes : Fin 5 → SccArcComparisonWord)
    (shape : ∀ i, tapes i = if i=0 then input else if i=1 then reply else []) :
    StackIndexEmbedding.tapesAt sccArcComparisonSlots (fun i => (tapes i).map id)
        (sccArcComparisonTapes [] [] saved) =
      sccArcComparisonTapes input reply saved := by
  funext slot
  by_cases mounted : ∃ i, sccArcComparisonSlots i = slot
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccArcComparisonSlots i ≠ slot := fun i eq => mounted ⟨i,eq⟩
    have notInput : slot ≠ 0 := (outside 0).symm
    have notReply : slot ≠ 1 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases slot <;> first | rfl | exact (notInput rfl).elim | exact (notReply rfl).elim

private noncomputable def sccArcComparisonRunRank (sources : Bool) (left right : ℕ)
    (suffix saved : SccArcComparisonWord) :
    let input := encodeSteinerUnarySccRankComparison left right suffix
    let size := (encodeSteinerUnarySccRankComparison left right []).length
    let reply := steinerUnarySccRankComparisonReply left right
    SccArcComparisonRun (sccArcComparisonCfg (some (.compare sources SccArcComparisonChild.main)) input [] saved)
      (sccArcComparisonCfg (some (sccArcComparisonReturn sources)) suffix reply saved)
      (steinerUnarySccRankComparisonClock.eval size) := by
  intro input size reply
  let first := initList SccArcComparisonChild input
  let last := steinerUnarySccRankComparisonHalted suffix reply
  let extra := sccArcComparisonTapes [] [] saved
  let mount := StackIndexEmbedding.mountedReturn sccArcComparisonSlots (sccArcComparisonTag sources)
    (sccArcComparisonReturn sources) extra
  have native := StackIndexEmbedding.mountedReturn_run sccArcComparisonSlots (sccArcComparisonTag sources)
    (sccArcComparisonReturn sources) extra (base := SccArcComparisonChild.m) (host := sccArcComparisonProgram) (fun _ => rfl)
    (steinerUnarySccRankComparisonMachine_run left right suffix)
  have entered : mount first =
      sccArcComparisonCfg (some (.compare sources SccArcComparisonChild.main)) input [] saved := by
    apply congrArg (fun tapes : SccArcComparisonTapes =>
      (⟨some (.compare sources SccArcComparisonChild.main),sccArcComparisonInitial,tapes⟩ : SccArcComparisonHost.Cfg))
    apply sccArcComparisonMountedTapes
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccArcComparisonCfg (some (sccArcComparisonReturn sources)) suffix reply saved := by
    apply congrArg (fun tapes : SccArcComparisonTapes =>
      (⟨some (sccArcComparisonReturn sources),sccArcComparisonInitial,tapes⟩ : SccArcComparisonHost.Cfg))
    apply sccArcComparisonMountedTapes
    intro i
    fin_cases i <;> rfl
  change SccArcComparisonRun (mount first) (mount last) (steinerUnarySccRankComparisonClock.eval size) at native
  rw [entered,returned] at native
  exact native

private def sccArcComparisonStashRun (pending : SccArcComparisonWord) (less equal : Bool) :
    SccArcComparisonRun
      (sccArcComparisonCfg (some .stash) pending [sccArcComparisonFlag less,sccArcComparisonFlag equal] [])
      (sccArcComparisonCfg (some (.compare false SccArcComparisonChild.main)) pending []
        [sccArcComparisonFlag equal,sccArcComparisonFlag less]) 3 := by
  let reply := [sccArcComparisonFlag less,sccArcComparisonFlag equal]
  let tapes := sccArcComparisonTapes pending reply []
  have run := sccArcComparisonStash.runAll (host := sccArcComparisonProgram) rfl reply tapes rfl rfl
  change SccArcComparisonRun (sccArcComparisonCfg (some .stash) pending reply [])
    ⟨some (.compare false SccArcComparisonChild.main),sccArcComparisonInitial,
      Function.update (Function.update tapes 5 ([]++reply.reverse++[])) 1 []⟩ 3 at run
  simp only [tapes,List.nil_append,List.append_nil,sccArcComparisonSetSaved,sccArcComparisonSetReply] at run
  exact run

private theorem sccArcComparisonReadFlag_exact (value : Bool) :
    sccArcComparisonReadFlag (some (sccArcComparisonFlag value)) = value := by
  cases value <;> rfl

private def sccArcComparisonFinishRun (suffix : SccArcComparisonWord)
    (lessSource equalSource lessTarget equalTarget : Bool) :
    SccArcComparisonRun (sccArcComparisonCfg (some .finish) suffix
      [sccArcComparisonFlag lessTarget,sccArcComparisonFlag equalTarget]
      [sccArcComparisonFlag equalSource,sccArcComparisonFlag lessSource])
      (steinerUnarySccArcComparisonHalted suffix (sccArcComparisonCombine lessSource equalSource lessTarget equalTarget)) 1 := by
  apply sccArcComparisonOne
  change some (TM2.stepAux (sccArcComparisonProgram .finish) sccArcComparisonInitial
    (sccArcComparisonTapes suffix [sccArcComparisonFlag lessTarget,sccArcComparisonFlag equalTarget]
      [sccArcComparisonFlag equalSource,sccArcComparisonFlag lessSource])) = _
  have savedAt (input reply saved : SccArcComparisonWord) : sccArcComparisonTapes input reply saved 5 = saved := rfl
  have replyAt (input reply saved : SccArcComparisonWord) : sccArcComparisonTapes input reply saved 1 = reply := rfl
  simp only [sccArcComparisonProgram,sccArcComparisonFinish,TM2.stepAux,savedAt,replyAt,List.head?_cons,
    List.tail_cons,sccArcComparisonSetSaved,sccArcComparisonSetReply,sccArcComparisonReadFlag_exact,
    steinerUnarySccArcComparisonHalted,sccArcComparisonCfg,sccArcComparisonCombine]
  rfl

/-- Both rank comparisons take linear time in the complete four-field frame. -/
noncomputable def steinerUnarySccArcComparisonClock : Polynomial ℕ :=
  Polynomial.C 5*Polynomial.X+Polynomial.C 4

/-- Compare the two directed arcs and return exact lexicographic order and equality. -/
noncomputable def steinerUnarySccArcComparisonMachine_run {n : ℕ} (left right : Fin n × Fin n)
    (suffix : SccArcComparisonWord) :
    let input := encodeSteinerUnarySccArcComparison left right suffix
    let size := (encodeSteinerUnarySccArcComparison left right []).length
    SccArcComparisonRun (initList steinerUnarySccArcComparisonMachine input)
      (steinerUnarySccArcComparisonHalted suffix (steinerUnarySccArcComparisonReply left right))
      (steinerUnarySccArcComparisonClock.eval size) := by
  intro input size
  let sourceLess := decide (left.1.val<right.1.val)
  let sourceEqual := decide (left.1.val=right.1.val)
  let targetLess := decide (left.2.val<right.2.val)
  let targetEqual := decide (left.2.val=right.2.val)
  let pending := encodeSteinerUnarySccRankComparison left.2.val right.2.val suffix
  let firstSize := (encodeSteinerUnarySccRankComparison left.1.val right.1.val []).length
  let lastSize := (encodeSteinerUnarySccRankComparison left.2.val right.2.val []).length
  let saved := [sccArcComparisonFlag sourceEqual,sccArcComparisonFlag sourceLess]
  have first := sccArcComparisonRunRank true left.1.val right.1.val pending []
  have parked := sccArcComparisonStashRun pending sourceLess sourceEqual
  have last := sccArcComparisonRunRank false left.2.val right.2.val suffix saved
  have finished := sccArcComparisonFinishRun suffix sourceLess sourceEqual targetLess targetEqual
  have combined : sccArcComparisonCombine sourceLess sourceEqual targetLess targetEqual =
      steinerUnarySccArcComparisonReply left right := sccArcComparisonCombine_exact left right
  rw [combined] at finished
  have run := sccArcComparisonThen (sccArcComparisonThen (sccArcComparisonThen first parked) last) finished
  have start : initList SccArcComparisonHost input =
      sccArcComparisonCfg (some (.compare true SccArcComparisonChild.main)) input [] [] := by
    apply congrArg (fun tapes : SccArcComparisonTapes =>
      (⟨some (.compare true SccArcComparisonChild.main),sccArcComparisonInitial,tapes⟩ : SccArcComparisonHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have sizeEq : size = firstSize+lastSize := by
    simp only [size,firstSize,lastSize,encodeSteinerUnarySccArcComparison,encodeSteinerUnarySccRankComparison,
      List.length_append,List.length_cons,List.length_replicate,List.length_nil]
    omega
  change SccArcComparisonRun (sccArcComparisonCfg (some (.compare true SccArcComparisonChild.main)) input [] [])
    (steinerUnarySccArcComparisonHalted suffix (steinerUnarySccArcComparisonReply left right))
    (steinerUnarySccRankComparisonClock.eval firstSize+3+steinerUnarySccRankComparisonClock.eval lastSize+1) at run
  rw [start]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccArcComparisonClock,steinerUnarySccRankComparisonClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
