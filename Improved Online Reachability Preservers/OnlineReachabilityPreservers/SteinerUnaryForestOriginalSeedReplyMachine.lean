import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerForestSeedReplyFrameMachine

/-! Read and frame a seed reply directly from the original graph and fair tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalReplySymbol := SteinerForestSeedReplySymbol

/-- The original coordinates, graph, and finite fair tape use the reader's native input format. -/
def encodeSteinerUnaryForestOriginalSeedReply {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestSeedReplySymbol :=
  (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).map Sum.inr

private abbrev OriginalReplyReader (h : ℕ) := steinerUnaryForestOriginalSeedLegMachine h
private abbrev OriginalReplyFramer := steinerForestSeedReplyFrameMachine
private abbrev OriginalReplyReaderLabel := (OriginalReplyReader 0).Λ
private abbrev OriginalReplyReaderRegister := (OriginalReplyReader 0).σ
private instance : Fintype OriginalReplyReaderLabel := (OriginalReplyReader 0).ΛFin
private instance : Fintype OriginalReplyReaderRegister := (OriginalReplyReader 0).σFin
private instance : Fintype OriginalReplyFramer.Λ := OriginalReplyFramer.ΛFin
private instance : Fintype OriginalReplyFramer.σ := OriginalReplyFramer.σFin

private inductive OriginalReplyLabel where
  | read (label : OriginalReplyReaderLabel) | frame (label : OriginalReplyFramer.Λ) | finish
  deriving Fintype

private abbrev OriginalReplyRegister := OriginalReplyReaderRegister × OriginalReplyFramer.σ
private abbrev OriginalReplyCode := StackMachineTag.Program (Fin 36) OriginalReplySymbol OriginalReplyLabel OriginalReplyRegister

private def originalReplyInitial : OriginalReplyRegister := ((OriginalReplyReader 0).initialState,OriginalReplyFramer.initialState)
private def originalReplyReaderLabel : OriginalReplyLabel := .read (OriginalReplyReader 0).main
private def originalReplyFrameLabel : OriginalReplyLabel := .frame OriginalReplyFramer.main
private def originalReplyFrameSlots : Fin 2 ↪ Fin 36 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 36) 17).toEmbedding

private def originalReplyReaderTag : StackMachineTag SteinerForestSeedLegLookupSymbol OriginalReplySymbol OriginalReplyReaderLabel
    OriginalReplyLabel OriginalReplyReaderRegister OriginalReplyRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (r,OriginalReplyFramer.initialState)
  readRegister := Prod.fst
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalReplyFrameTag : StackMachineTag OriginalReplySymbol OriginalReplySymbol OriginalReplyFramer.Λ
    OriginalReplyLabel OriginalReplyFramer.σ OriginalReplyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((OriginalReplyReader 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalReplyProgram (h : ℕ) : OriginalReplyLabel → OriginalReplyCode
  | .read label => StackIndexEmbedding.statement (Function.Embedding.refl _)
      (originalReplyReaderTag.returningStatement originalReplyFrameLabel ((OriginalReplyReader h).m label))
  | .frame label => StackIndexEmbedding.statement originalReplyFrameSlots
      (originalReplyFrameTag.returningStatement .finish (OriginalReplyFramer.m label))
  | .finish => halt

/-- Run the original seed reader and frame its result on the reader's output tape. -/
abbrev steinerUnaryForestOriginalSeedReplyMachine (h : ℕ) : FinTM2 where
  K := Fin 36
  k₀ := 32
  k₁ := 17
  Γ _ := OriginalReplySymbol
  Λ := OriginalReplyLabel
  σ := OriginalReplyRegister
  m := originalReplyProgram h
  main := originalReplyReaderLabel
  initialState := originalReplyInitial

private def originalReplyCfg (h : ℕ) (label : Option OriginalReplyLabel) (port : Fin 36) (word : List OriginalReplySymbol) :
    (steinerUnaryForestOriginalSeedReplyMachine h).Cfg :=
  ⟨label,originalReplyInitial,Function.update (fun _ => []) port word⟩

private abbrev OriginalReplyRun {h : ℕ} (first last : (steinerUnaryForestOriginalSeedReplyMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalSeedReplyMachine h).step first (some last) steps

private def originalReplyThen {h : ℕ} {a b c : (steinerUnaryForestOriginalSeedReplyMachine h).Cfg} {x y : ℕ}
    (first : OriginalReplyRun (h := h) a b x) (last : OriginalReplyRun (h := h) b c y) : OriginalReplyRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private noncomputable def originalReplyRead (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestOriginalSeedLeg graph tape coords
    let out := steinerUnaryForestOriginalSeedLegAnswer h graph tape coords
    OriginalReplyRun (h := h) (originalReplyCfg h (some originalReplyReaderLabel) 32 (raw.map Sum.inr))
      (originalReplyCfg h (some originalReplyFrameLabel) 17 (out.map Sum.inr))
      ((steinerUnaryForestOriginalSeedLegClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalSeedLeg graph tape coords
  let out := steinerUnaryForestOriginalSeedLegAnswer h graph tape coords
  let extra : Fin 36 → List OriginalReplySymbol := fun _ => []
  let slots : Fin 36 ↪ Fin 36 := Function.Embedding.refl _
  have empty (slot : Fin 36) : extra (slots slot) = [] := rfl
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton slots originalReplyReaderTag originalReplyFrameLabel extra empty
    (initList (OriginalReplyReader h) raw) 32 raw originalReplyReaderLabel originalReplyInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton slots originalReplyReaderTag originalReplyFrameLabel extra empty
    (haltList (OriginalReplyReader h) out) 17 out originalReplyFrameLabel originalReplyInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalReplyReader h) raw (some out) ((steinerUnaryForestOriginalSeedLegClock h).eval raw.length) :=
    steinerUnaryForestOriginalSeedLegMachine_run h graph tape coords
  have run := StackIndexEmbedding.mountedReturn_run slots originalReplyReaderTag originalReplyFrameLabel extra
    (base := (OriginalReplyReader h).m) (host := originalReplyProgram h) (fun _ => rfl) child
  rw [start,stop] at run
  exact run

private noncomputable def originalReplyFrame (h : ℕ) (reply : SteinerForestSeedReply) :
    let raw := encodeSteinerForestSeedReply reply
    let out := steinerForestSeedReplyFrame reply
    OriginalReplyRun (h := h) (originalReplyCfg h (some originalReplyFrameLabel) 17 raw)
      (originalReplyCfg h (some .finish) 17 out) (steinerForestSeedReplyFrameClock.eval raw.length) := by
  let raw := encodeSteinerForestSeedReply reply
  let out := steinerForestSeedReplyFrame reply
  let extra : Fin 36 → List OriginalReplySymbol := fun _ => []
  have empty (slot : Fin 2) : extra (originalReplyFrameSlots slot) = [] := rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalReplyFrameSlots originalReplyFrameTag .finish extra empty rfl
    (initList OriginalReplyFramer raw) 0 raw originalReplyFrameLabel originalReplyInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalReplyFrameSlots originalReplyFrameTag .finish extra empty rfl
    (haltList OriginalReplyFramer out) 0 out .finish originalReplyInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalReplyFramer raw (some out) (steinerForestSeedReplyFrameClock.eval raw.length) :=
    steinerForestSeedReplyFrameMachine_run reply
  have run := StackIndexEmbedding.mountedReturn_run originalReplyFrameSlots originalReplyFrameTag .finish extra
    (base := OriginalReplyFramer.m) (host := originalReplyProgram h) (fun _ => rfl) child
  rw [start,stop] at run
  exact run

/-- A single polynomial bounds the original reader and the linear reply framing. -/
noncomputable def steinerUnaryForestOriginalSeedReplyClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalSeedLegClock h+steinerForestSeedReplyFrameClock.comp (steinerUnaryForestOriginalSeedLegFrame h)+Polynomial.C 1

/-- The reader's own reply flows immediately into the framing step and ends on the same tape. -/
noncomputable def steinerUnaryForestOriginalSeedReplyMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestSeedReply)
    (source : encodeSteinerForestSeedReply reply = (steinerUnaryForestOriginalSeedLegAnswer h graph tape coords).map Sum.inr) :
    let raw := encodeSteinerUnaryForestOriginalSeedReply graph tape coords
    TM2OutputsInTime (steinerUnaryForestOriginalSeedReplyMachine h) raw (some (steinerForestSeedReplyFrame reply))
      ((steinerUnaryForestOriginalSeedReplyClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalSeedReply graph tape coords
  let out := steinerForestSeedReplyFrame reply
  have read := originalReplyRead h graph tape coords
  have frame := originalReplyFrame h reply
  change OriginalReplyRun (h := h) (originalReplyCfg h (some originalReplyFrameLabel) 17 (encodeSteinerForestSeedReply reply))
    (originalReplyCfg h (some .finish) 17 out) _ at frame
  rw [source] at frame
  have stop : OriginalReplyRun (h := h) (originalReplyCfg h (some .finish) 17 out) (originalReplyCfg h none 17 out) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := originalReplyThen (originalReplyThen read frame) stop
  have start : originalReplyCfg h (some originalReplyReaderLabel) 32 raw = initList (steinerUnaryForestOriginalSeedReplyMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some originalReplyReaderLabel) originalReplyInitial)
    funext port; fin_cases port <;> rfl
  have finish : originalReplyCfg h none 17 out = haltList (steinerUnaryForestOriginalSeedReplyMachine h) out := by
    apply congrArg (TM2.Cfg.mk none originalReplyInitial)
    funext port; fin_cases port <;> rfl
  change OriginalReplyRun (h := h) (originalReplyCfg h (some originalReplyReaderLabel) 32 raw) (originalReplyCfg h none 17 out) _ at run
  rw [start,finish] at run
  have inputSize : raw.length = (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := List.length_map Sum.inr
  have actualSize : (encodeSteinerForestSeedReply reply).length ≤ (steinerUnaryForestOriginalSeedLegFrame h).eval raw.length := by
    rw [source,List.length_map,inputSize]
    exact steinerUnaryForestOriginalSeedLegAnswer_length_le h graph tape coords
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryForestOriginalSeedLegClock h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length+
    steinerForestSeedReplyFrameClock.eval ((steinerUnaryForestOriginalSeedLegAnswer h graph tape coords).map Sum.inr).length+1 ≤
      (steinerUnaryForestOriginalSeedReplyClock h).eval raw.length
  rw [← source,← inputSize]
  simp only [steinerUnaryForestOriginalSeedReplyClock,steinerForestSeedReplyFrameClock,Polynomial.eval_add,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The three proved wire cases determine a typed reply for every finite original tape. -/
noncomputable def steinerForestOriginalSeedReply (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) : SteinerForestSeedReply :=
  (encodeSteinerForestSeedReply_original h graph tape trial root tier side node).choose

theorem steinerForestOriginalSeedReply_encoded (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    encodeSteinerForestSeedReply (steinerForestOriginalSeedReply h graph tape trial root tier side node) =
      (steinerUnaryForestOriginalSeedLegAnswer h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩).map Sum.inr :=
  (encodeSteinerForestSeedReply_original h graph tape trial root tier side node).choose_spec

/-- The original graph and finite fair tape give a complete native run at every canonical leg. -/
noncomputable def steinerUnaryForestOriginalSeedReplyMachine_run_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let raw := encodeSteinerUnaryForestOriginalSeedReply graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let out := steinerForestSeedReplyFrame (steinerForestOriginalSeedReply h graph tape trial root tier side node)
    TM2OutputsInTime (steinerUnaryForestOriginalSeedReplyMachine h) raw (some out)
      ((steinerUnaryForestOriginalSeedReplyClock h).eval raw.length) :=
  steinerUnaryForestOriginalSeedReplyMachine_run h graph tape _ _
    (steinerForestOriginalSeedReply_encoded h graph tape trial root tier side node)

/-- The framing may add one symbol to the polynomial output frame of the original reader. -/
noncomputable def steinerUnaryForestOriginalSeedReplyFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalSeedLegFrame h+Polynomial.C 1

theorem steinerUnaryForestOriginalSeedReplyFrame_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestSeedReply)
    (source : encodeSteinerForestSeedReply reply = (steinerUnaryForestOriginalSeedLegAnswer h graph tape coords).map Sum.inr) :
    (steinerForestSeedReplyFrame reply).length ≤ (steinerUnaryForestOriginalSeedReplyFrame h).eval
      (encodeSteinerUnaryForestOriginalSeedReply graph tape coords).length := by
  have length := steinerForestSeedReplyFrame_length_le reply
  rw [source,List.length_map] at length
  have before := steinerUnaryForestOriginalSeedLegAnswer_length_le h graph tape coords
  simp only [steinerUnaryForestOriginalSeedReplyFrame,encodeSteinerUnaryForestOriginalSeedReply,List.length_map,Polynomial.eval_add,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
