import OnlineReachabilityPreservers.SteinerUnaryThinPacketServeMachine
import OnlineReachabilityPreservers.SteinerUnaryThinQueueFrameMachine

/-! Frame and serve the next reveal, carrying its table into the following reveal. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinQueueStepSymbol := SteinerThinTraceSymbol
private abbrev ThinQueueStepWord := List ThinQueueStepSymbol
private abbrev ThinQueueStepFields := SteinerThinTraceField → List SteinerGraphSeedStartSymbol
private abbrev ThinQueueStepPorts := Fin (88+1)
private abbrev ThinQueueStepFrame := steinerUnaryThinQueueFrameMachine
private abbrev ThinQueueStepServe := steinerUnaryThinPacketServeMachine
private instance : Fintype ThinQueueStepSymbol := ThinQueueStepServe.Γk₀Fin
private instance : Fintype ThinQueueStepFrame.Λ := ThinQueueStepFrame.ΛFin
private instance : Fintype ThinQueueStepFrame.σ := ThinQueueStepFrame.σFin
private instance : Fintype ThinQueueStepServe.Λ := ThinQueueStepServe.ΛFin
private instance : Fintype ThinQueueStepServe.σ := ThinQueueStepServe.σFin

private inductive ThinQueueStepLabel where
  | next | frame (state : ThinQueueStepFrame.Λ) | serve (state : ThinQueueStepServe.Λ) | clear (target : Bool)
  deriving Fintype

private abbrev ThinQueueStepRegister := Option ThinQueueStepSymbol × ThinQueueStepFrame.σ × ThinQueueStepServe.σ
private abbrev ThinQueueStepCode := StackMachineTag.Program ThinQueueStepPorts ThinQueueStepSymbol
  ThinQueueStepLabel ThinQueueStepRegister
private def thinQueueStepInitial : ThinQueueStepRegister := (none,ThinQueueStepFrame.initialState,ThinQueueStepServe.initialState)
private def thinQueueStepSeen (_ : ThinQueueStepRegister) (seen : Option ThinQueueStepSymbol) : ThinQueueStepRegister :=
  (seen,ThinQueueStepFrame.initialState,ThinQueueStepServe.initialState)
private def thinQueueStepGoto (label : ThinQueueStepLabel) : ThinQueueStepCode := load (fun _ => thinQueueStepInitial) (goto fun _ => label)
private def thinQueueStepFrameEntry : ThinQueueStepLabel := .frame ThinQueueStepFrame.main
private def thinQueueStepServeEntry : ThinQueueStepLabel := .serve ThinQueueStepServe.main
private def thinQueueStepClearSlot (target : Bool) : ThinQueueStepPorts := if target then 79 else 78
private def thinQueueStepAfterClear (target : Bool) : ThinQueueStepLabel := if target then .next else .clear true

private def thinQueueStepFrameSlots : Fin 4 ↪ ThinQueueStepPorts where
  toFun := ![88,78,79,87]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def thinQueueStepServeSlots : Fin 88 ↪ ThinQueueStepPorts := Fin.castAddEmb 1

private def thinQueueStepFrameTag : StackMachineTag ThinQueueStepSymbol ThinQueueStepSymbol ThinQueueStepFrame.Λ
    ThinQueueStepLabel ThinQueueStepFrame.σ ThinQueueStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister frame := (none,frame,ThinQueueStepServe.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinQueueStepServeTag : StackMachineTag ThinQueueStepSymbol ThinQueueStepSymbol ThinQueueStepServe.Λ
    ThinQueueStepLabel ThinQueueStepServe.σ ThinQueueStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister serve := (none,ThinQueueStepFrame.initialState,serve)
  readRegister := fun r => r.2.2
  writeLabel := .serve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinQueueStepProgram : ThinQueueStepLabel → ThinQueueStepCode
  | .next => peek 88 thinQueueStepSeen <|
      branch (fun r => r.1.isSome) (thinQueueStepGoto thinQueueStepFrameEntry) (load (fun _ => thinQueueStepInitial) halt)
  | .frame state => StackIndexEmbedding.statement thinQueueStepFrameSlots
      (thinQueueStepFrameTag.returningStatement thinQueueStepServeEntry (ThinQueueStepFrame.m state))
  | .serve state => StackIndexEmbedding.statement thinQueueStepServeSlots
      (thinQueueStepServeTag.returningStatement (.clear false) (ThinQueueStepServe.m state))
  | .clear target => pop (thinQueueStepClearSlot target) thinQueueStepSeen <|
      branch (fun r => r.1.isSome) (thinQueueStepGoto (.clear target)) (thinQueueStepGoto (thinQueueStepAfterClear target))

/-- Reuse both native workers, with the later arrivals held on their own tape. -/
abbrev steinerUnaryThinQueueStepMachine : FinTM2 where
  K := ThinQueueStepPorts
  k₀ := 88
  k₁ := 77
  Γ _ := ThinQueueStepSymbol
  Λ := ThinQueueStepLabel
  σ := ThinQueueStepRegister
  main := .next
  initialState := thinQueueStepInitial
  m := thinQueueStepProgram

private abbrev ThinQueueStepHost := steinerUnaryThinQueueStepMachine
private def thinQueueStepTapes (lower : Fin 88 → ThinQueueStepWord) (queue : ThinQueueStepWord) : ThinQueueStepPorts → ThinQueueStepWord :=
  Fin.addCases lower (fun _ : Fin 1 => queue)
private def thinQueueStepCfg (state : Option ThinQueueStepLabel) (lower : Fin 88 → ThinQueueStepWord) (queue : ThinQueueStepWord) :
    ThinQueueStepHost.Cfg := ⟨state,thinQueueStepInitial,thinQueueStepTapes lower queue⟩
private abbrev ThinQueueStepRun (first last : ThinQueueStepHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinQueueStepHost.step first (some last) time

/-- A reveal boundary has no pending endpoint fields and keeps the live table and records. -/
def steinerUnaryThinQueueStepReady (fields : ThinQueueStepFields) (queue table records : ThinQueueStepWord) : ThinQueueStepHost.Cfg :=
  thinQueueStepCfg (some .next) (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk queue

/-- Finish when the remaining reveal queue is empty. -/
def steinerUnaryThinQueueStepHalted (fields : ThinQueueStepFields) (table records : ThinQueueStepWord) : ThinQueueStepHost.Cfg :=
  thinQueueStepCfg none (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk []

theorem steinerUnaryThinQueueStepReady_tapes (fields : ThinQueueStepFields) (queue table records : ThinQueueStepWord) :
    (steinerUnaryThinQueueStepReady fields queue table records).stk=
      (fun port => Fin.addCases (m := 88) (n := 1) (motive := fun _ : ThinQueueStepPorts => ThinQueueStepWord)
        (fun i : Fin 88 => Fin.addCases (m := 78) (n := 10) (motive := fun _ : Fin 88 => ThinQueueStepWord)
          (fun i : Fin 78 => if i=76 then table else if i=77 then records else [])
          (![ [],[],(fields .dimension).reverse.map Sum.inr,(fields .supply).reverse.map Sum.inr,
            (fields .arcs).reverse.map Sum.inr,(fields .tableKeys).reverse.map Sum.inr,(fields .ceiling).reverse.map Sum.inr,
            (fields .factor).reverse.map Sum.inr,(fields .samples).reverse.map Sum.inr,[] ] : Fin 10 → ThinQueueStepWord) i)
        (fun _ : Fin 1 => queue) port) := by
  unfold steinerUnaryThinQueueStepReady thinQueueStepCfg thinQueueStepTapes
  rw [steinerUnaryThinPacketServeStart_tapes]

private def thinQueueStepThen {first middle last : ThinQueueStepHost.Cfg} {x y : ℕ}
    (before : ThinQueueStepRun first middle x) (after : ThinQueueStepRun middle last y) : ThinQueueStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- With no further reveal the solver state is already final. -/
def steinerUnaryThinQueueStepMachine_empty (fields : ThinQueueStepFields) (table records : ThinQueueStepWord) :
    ThinQueueStepRun (steinerUnaryThinQueueStepReady fields [] table records)
      (steinerUnaryThinQueueStepHalted fields table records) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private def thinQueueStepOpen (fields : ThinQueueStepFields) (head : ThinQueueStepSymbol) (tail table records : ThinQueueStepWord) :
    ThinQueueStepRun (steinerUnaryThinQueueStepReady fields (head::tail) table records)
      (thinQueueStepCfg (some thinQueueStepFrameEntry)
        (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk (head::tail)) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem thinQueueStepFrameLower (low : Fin 88 → ThinQueueStepWord) (queue : ThinQueueStepWord)
    (state : ThinQueueStepFrame.Cfg) :
    StackIndexEmbedding.tapesAt thinQueueStepFrameSlots state.stk (thinQueueStepTapes low queue)=
      thinQueueStepTapes (Function.update (Function.update (Function.update low 78 (state.stk 1))
        79 (state.stk 2)) 87 (state.stk 3)) (state.stk 0) := by
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    simp only [thinQueueStepTapes,Fin.addCases_left]
    by_cases a : i=78
    · subst i
      rw [Function.update_of_ne (by decide : (78 : Fin 88)≠87),Function.update_of_ne (by decide : (78 : Fin 88)≠79),Function.update_self]
      change StackIndexEmbedding.tapesAt thinQueueStepFrameSlots state.stk (thinQueueStepTapes low queue) (thinQueueStepFrameSlots 1)=_
      rw [StackIndexEmbedding.tapesAt_image]
    by_cases b : i=79
    · subst i
      rw [Function.update_of_ne (by decide : (79 : Fin 88)≠87),Function.update_self]
      change StackIndexEmbedding.tapesAt thinQueueStepFrameSlots state.stk (thinQueueStepTapes low queue) (thinQueueStepFrameSlots 2)=_
      rw [StackIndexEmbedding.tapesAt_image]
    by_cases c : i=87
    · subst i
      rw [Function.update_self]
      change StackIndexEmbedding.tapesAt thinQueueStepFrameSlots state.stk (thinQueueStepTapes low queue) (thinQueueStepFrameSlots 3)=_
      rw [StackIndexEmbedding.tapesAt_image]
    have outside (child : Fin 4) : thinQueueStepFrameSlots child≠i.castAdd 1 := by
      intro equal
      fin_cases child
      · have value := congrArg Fin.val equal
        change 88=i.val at value
        omega
      · exact a (Fin.ext (congrArg Fin.val equal).symm)
      · exact b (Fin.ext (congrArg Fin.val equal).symm)
      · exact c (Fin.ext (congrArg Fin.val equal).symm)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne c,Function.update_of_ne b,Function.update_of_ne a]
    simp only [thinQueueStepTapes,Fin.addCases_left]
  · intro i
    have only : i=0 := Subsingleton.elim i 0
    subst i
    simp only [thinQueueStepTapes,Fin.addCases_right]
    change StackIndexEmbedding.tapesAt thinQueueStepFrameSlots state.stk (thinQueueStepTapes low queue) (thinQueueStepFrameSlots 0)=_
    rw [StackIndexEmbedding.tapesAt_image]

private noncomputable def thinQueueStepFrameMounted (low : Fin 88 → ThinQueueStepWord) (queue : ThinQueueStepWord)
    (state : ThinQueueStepFrame.Cfg) : ThinQueueStepHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinQueueStepFrameSlots thinQueueStepFrameTag thinQueueStepServeEntry (thinQueueStepTapes low queue) state

private theorem thinQueueStepFrameMounted_tapes (low : Fin 88 → ThinQueueStepWord) (queue : ThinQueueStepWord)
    (state : ThinQueueStepFrame.Cfg) :
    (thinQueueStepFrameMounted low queue state).stk =
      thinQueueStepTapes (Function.update (Function.update (Function.update low 78 (state.stk 1))
        79 (state.stk 2)) 87 (state.stk 3)) (state.stk 0) := by
  change StackIndexEmbedding.tapesAt thinQueueStepFrameSlots (fun i => (state.stk i).map id) (thinQueueStepTapes low queue)=_
  simpa only [List.map_id] using thinQueueStepFrameLower low queue state

private noncomputable def thinQueueStepServeMounted (queue : ThinQueueStepWord) (state : ThinQueueStepServe.Cfg) : ThinQueueStepHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinQueueStepServeSlots thinQueueStepServeTag (.clear false)
    (thinQueueStepTapes (fun _ => []) queue) state

private theorem thinQueueStepServeMounted_tapes (queue : ThinQueueStepWord) (state : ThinQueueStepServe.Cfg) :
    (thinQueueStepServeMounted queue state).stk=thinQueueStepTapes state.stk queue := by
  change StackIndexEmbedding.tapesAt thinQueueStepServeSlots (fun i => (state.stk i).map id)
    (thinQueueStepTapes (fun _ => []) queue)=_
  simp only [List.map_id]
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    simp only [thinQueueStepTapes,Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinQueueStepServeSlots state.stk (thinQueueStepTapes (fun _ => []) queue)
      (thinQueueStepServeSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinQueueStepTapes,Fin.addCases_right]
    · intro child equal
      have values := congrArg Fin.val equal
      change child.val=88+i.val at values
      omega

private noncomputable def thinQueueStepFrameRun {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) (rest : List (Fin n × Fin n))
    (tail table records : ThinQueueStepWord) :
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let queue := encodeSteinerUnaryThinQueue (demand::rest)++tail
    let later := encodeSteinerUnaryThinQueue rest++tail
    let low := (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk
    ThinQueueStepRun (thinQueueStepCfg (some thinQueueStepFrameEntry) low queue)
      (thinQueueStepServeMounted later (steinerUnaryThinPacketServeStart fields table records))
      (demand.1.val+demand.2.val+3) := by
  intro fields queue later low
  let initialFrame := steinerUnaryThinQueueFrameStart queue []
  let final := steinerUnaryThinQueueFrameHalted later ((fields .source).reverse.map Sum.inr) ((fields .target).reverse.map Sum.inr) []
  have child := steinerUnaryThinQueueFrameMachine_run demand rest tail []
  have keysAgree := steinerUnaryThinQueueFrame_writerKeys arcs keys ceiling factor samples demand supply
  change _ ∧ _ at keysAgree
  rw [keysAgree.1,keysAgree.2] at child
  have run := StackIndexEmbedding.mountedReturn_run thinQueueStepFrameSlots thinQueueStepFrameTag thinQueueStepServeEntry
    (thinQueueStepTapes low queue) (base := ThinQueueStepFrame.m) (host := thinQueueStepProgram) (fun _ => rfl) child
  change ThinQueueStepRun (thinQueueStepFrameMounted low queue initialFrame) (thinQueueStepFrameMounted low queue final) _ at run
  have scratch : low 87=[] := rfl
  have neutral (p : Fin 88) (h : low p=[]) : Function.update low p []=low := by
    rw [← h,Function.update_eq_self]
  have opened : thinQueueStepFrameMounted low queue initialFrame=thinQueueStepCfg (some thinQueueStepFrameEntry) low queue := by
    have tapes := thinQueueStepFrameMounted_tapes low queue initialFrame
    rw [show initialFrame.stk=![queue,[],[],[]] from steinerUnaryThinQueueFrameStart_stk queue []] at tapes
    change (thinQueueStepFrameMounted low queue initialFrame).stk=
      thinQueueStepTapes (Function.update (Function.update (Function.update low 78 []) 79 []) 87 []) queue at tapes
    rw [neutral 78 rfl,neutral 79 rfl,neutral 87 scratch] at tapes
    exact congrArg (TM2.Cfg.mk (some thinQueueStepFrameEntry) thinQueueStepInitial) tapes
  have returned : thinQueueStepFrameMounted low queue final=
      thinQueueStepServeMounted later (steinerUnaryThinPacketServeStart fields table records) := by
    have tapes := thinQueueStepFrameMounted_tapes low queue final
    change (thinQueueStepFrameMounted low queue final).stk=thinQueueStepTapes
      (Function.update (Function.update (Function.update low 78 ((fields .source).reverse.map Sum.inr))
        79 ((fields .target).reverse.map Sum.inr)) 87 []) later at tapes
    have cleanScratch : Function.update (Function.update low 78 ((fields .source).reverse.map Sum.inr))
        79 ((fields .target).reverse.map Sum.inr) 87=[] := rfl
    rw [← cleanScratch,Function.update_eq_self,steinerUnaryThinPacketServeStart_endpoints] at tapes
    have goal := thinQueueStepServeMounted_tapes later (steinerUnaryThinPacketServeStart fields table records)
    exact congrArg (TM2.Cfg.mk (some thinQueueStepServeEntry) thinQueueStepInitial) (tapes.trans goal.symm)
  rw [opened,returned] at run
  exact run

private theorem thinQueueStepSetClear (target : Bool) (lower : Fin 88 → ThinQueueStepWord) (queue word : ThinQueueStepWord) :
    Function.update (thinQueueStepTapes lower queue) (thinQueueStepClearSlot target) word=
      thinQueueStepTapes (Function.update lower (if target then 79 else 78) word) queue := by
  let port : Fin 88 := if target then 79 else 78
  have lifted : thinQueueStepClearSlot target=port.castAdd 1 := by cases target <;> rfl
  rw [lifted]
  change Function.update (thinQueueStepTapes lower queue) (port.castAdd 1) word=
    thinQueueStepTapes (Function.update lower port word) queue
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    by_cases here : i=port
    · subst i
      simp only [Function.update_self,thinQueueStepTapes,Fin.addCases_left]
    · have away : i.castAdd 1≠port.castAdd 1 := by
        intro same
        exact here (Fin.ext (congrArg (Fin.val : ThinQueueStepPorts → ℕ) same))
      rw [Function.update_of_ne away]
      simp only [thinQueueStepTapes,Fin.addCases_left,Function.update_of_ne here]
  · intro i
    have outside : i.natAdd 88≠port.castAdd 1 := by
      intro equal
      have values := congrArg Fin.val equal
      change 88+i.val=port.val at values
      omega
    rw [Function.update_of_ne outside]
    simp only [thinQueueStepTapes,Fin.addCases_right]

private def thinQueueStepClearRun (target : Bool) (lower : Fin 88 → ThinQueueStepWord) (queue word : ThinQueueStepWord) :
    let port : Fin 88 := if target then 79 else 78
    ThinQueueStepRun (thinQueueStepCfg (some (.clear target)) (Function.update lower port word) queue)
      (thinQueueStepCfg (some (thinQueueStepAfterClear target)) (Function.update lower port []) queue) (word.length+1) := by
  intro port
  have bankPort : (if target then (79 : Fin 88) else 78)=port := rfl
  induction word with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have read : (thinQueueStepTapes (Function.update lower port []) queue) (thinQueueStepClearSlot target)=[] := by
      cases target <;> rfl
    change some (TM2.stepAux (thinQueueStepProgram (.clear target)) thinQueueStepInitial
      (thinQueueStepTapes (Function.update lower port []) queue))=_
    simp only [thinQueueStepProgram,TM2.stepAux,read,List.head?_nil,List.tail_nil,thinQueueStepSeen,Option.isSome_none,
      Bool.cond_false,thinQueueStepGoto,thinQueueStepSetClear,bankPort,Function.update_idem,thinQueueStepCfg]
    rfl
  | cons bit rest ih =>
    have tick : ThinQueueStepRun (thinQueueStepCfg (some (.clear target)) (Function.update lower port (bit::rest)) queue)
        (thinQueueStepCfg (some (.clear target)) (Function.update lower port rest) queue) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have read : (thinQueueStepTapes (Function.update lower port (bit::rest)) queue) (thinQueueStepClearSlot target)=bit::rest := by
        cases target <;> rfl
      change some (TM2.stepAux (thinQueueStepProgram (.clear target)) thinQueueStepInitial
        (thinQueueStepTapes (Function.update lower port (bit::rest)) queue))=_
      simp only [thinQueueStepProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,thinQueueStepSeen,Option.isSome_some,
        Bool.cond_true,thinQueueStepGoto,thinQueueStepSetClear,bankPort,Function.update_idem,thinQueueStepCfg]
      rfl
    simpa only [List.length_cons,show 1+(rest.length+1)=rest.length+1+1 by omega] using thinQueueStepThen tick ih

private def thinQueueStepClearBoth (fields : ThinQueueStepFields) (queue table records : ThinQueueStepWord) :
    let source := (fields .source).reverse.map (Sum.inr : SteinerGraphSeedStartSymbol → ThinQueueStepSymbol)
    let target := (fields .target).reverse.map (Sum.inr : SteinerGraphSeedStartSymbol → ThinQueueStepSymbol)
    ThinQueueStepRun (thinQueueStepCfg (some (.clear false)) (steinerUnaryThinPacketServeHalted fields table records).stk queue)
      (steinerUnaryThinQueueStepReady fields queue table records) (source.length+target.length+2) := by
  intro source target
  let bank := (steinerUnaryThinPacketServeHalted fields table records).stk
  have first := thinQueueStepClearRun false bank queue source
  have last := thinQueueStepClearRun true (Function.update bank 78 []) queue target
  change ThinQueueStepRun (thinQueueStepCfg (some (.clear false)) (Function.update bank 78 source) queue)
    (thinQueueStepCfg (some (.clear true)) (Function.update bank 78 []) queue) _ at first
  change ThinQueueStepRun (thinQueueStepCfg (some (.clear true)) (Function.update (Function.update bank 78 []) 79 target) queue)
    (thinQueueStepCfg (some .next) (Function.update (Function.update bank 78 []) 79 []) queue) _ at last
  have sourceAt : bank 78=source := rfl
  have targetAt : Function.update bank 78 [] 79=target := rfl
  rw [← sourceAt,Function.update_eq_self] at first
  rw [← targetAt,Function.update_eq_self,steinerUnaryThinPacketServeHalted_clearEndpoints] at last
  have combined := thinQueueStepThen first last
  rw [sourceAt,targetAt] at combined
  simpa only [steinerUnaryThinQueueStepReady,show source.length+1+(target.length+1)=source.length+target.length+2 by omega] using combined

/-- Advance one online reveal and return to the ready boundary with every later reveal untouched. -/
noncomputable def steinerUnaryThinQueueStepMachine_one {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ)
    (rest : List (Fin n × Fin n)) (tail saved : ThinQueueStepWord) :
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let table := steinerUnaryThinLiveTable cells
    let packet := steinerUnaryThinPacketWriterAnswer fields
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let service := steinerUnaryThinLiveRecord samples factor updated demand
    let ending := steinerUnaryThinLiveTable updated.1
    let queue := encodeSteinerUnaryThinQueue (demand::rest)++tail
    let later := encodeSteinerUnaryThinQueue rest++tail
    ThinQueueStepRun (steinerUnaryThinQueueStepReady fields queue table.reverse saved)
      (steinerUnaryThinQueueStepReady fields later ending.reverse (service.reverse++saved))
      (steinerUnaryThinPacketWriterTime fields+steinerUnaryThinLiveSolveTime (table.length+packet.length+1)+
        2*demand.1.val+2*demand.2.val+9) := by
  intro fields table packet updated service ending queue later
  have present : queue≠[] := List.append_ne_nil_of_left_ne_nil (encodeSteinerUnaryThinQueue_cons_ne_nil demand rest) tail
  have begin : ThinQueueStepRun (steinerUnaryThinQueueStepReady fields queue table.reverse saved)
      (thinQueueStepCfg (some thinQueueStepFrameEntry)
        (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table.reverse saved).stk queue) 1 := by
    cases shape : queue with
    | nil => exact (present shape).elim
    | cons head tail => exact thinQueueStepOpen fields head tail table.reverse saved
  have framed := thinQueueStepFrameRun arcs keys ceiling factor samples demand supply rest tail table.reverse saved
  have child := steinerUnaryThinPacketServeMachine_run arcs keys cells ceiling factor samples demand supply saved
  have ran := StackIndexEmbedding.mountedReturn_run thinQueueStepServeSlots thinQueueStepServeTag (.clear false)
    (thinQueueStepTapes (fun _ => []) later) (base := ThinQueueStepServe.m) (host := thinQueueStepProgram) (fun _ => rfl) child
  let halted := steinerUnaryThinPacketServeHalted fields ending.reverse (service.reverse++saved)
  change ThinQueueStepRun (thinQueueStepServeMounted later (steinerUnaryThinPacketServeStart fields table.reverse saved))
    (thinQueueStepServeMounted later halted) _ at ran
  have atClear : thinQueueStepServeMounted later halted=thinQueueStepCfg (some (.clear false)) halted.stk later :=
    congrArg (TM2.Cfg.mk (some (ThinQueueStepLabel.clear false)) thinQueueStepInitial) (thinQueueStepServeMounted_tapes later halted)
  rw [atClear] at ran
  have clear := thinQueueStepClearBoth fields later ending.reverse (service.reverse++saved)
  have all := thinQueueStepThen (thinQueueStepThen (thinQueueStepThen begin framed) ran) clear
  have sLen : (fields .source).length=demand.1.val+1 := by
    change (List.replicate demand.1.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length=_
    simp only [List.length_append,List.length_replicate,List.length_singleton]
  have tLen : (fields .target).length=demand.2.val+1 := by
    change (List.replicate demand.2.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length=_
    simp only [List.length_append,List.length_replicate,List.length_singleton]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [List.length_map,List.length_reverse,sLen,tLen]
  dsimp only [fields,table,packet]
  omega

end OnlineReachabilityPreservers
