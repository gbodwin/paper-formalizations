import OnlineReachabilityPreservers.SteinerUnaryLateIntervalOriginalMachine
import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Assemble the actual thin classifier frame while keeping its reusable fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinClassifierFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinClassifierFrameWord := List ThinClassifierFrameSymbol
private instance : DecidableEq ThinClassifierFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Inhabited ThinClassifierFrameSymbol := ⟨Sum.inl ()⟩
private instance : Fintype ThinClassifierFrameSymbol := steinerUnaryLateIntervalOriginalMachine.Γk₀Fin

private abbrev ThinFrameClone := steinerStackWordClone ThinClassifierFrameSymbol
private instance : Fintype ThinFrameClone.Λ := ThinFrameClone.ΛFin

private inductive ThinFrameField where
  | graph | request | probes | threshold
  deriving DecidableEq

private instance : Fintype ThinFrameField where
  elems := {.graph,.request,.probes,.threshold}
  complete := by intro field; cases field <;> decide

private inductive ThinFrameLabel where
  | prefix (field : ThinFrameField)
  | clone (field : ThinFrameField) (phase : ThinFrameClone.Λ)
  | finish
  deriving Fintype

private abbrev ThinFrameProgram :=
  StackMachineTag.Program (Fin 7) ThinClassifierFrameSymbol ThinFrameLabel (Option ThinClassifierFrameSymbol)

private def thinFrameIndex : ThinFrameField → Fin 4
  | .graph => 0
  | .request => 1
  | .probes => 2
  | .threshold => 3

private def thinFrameSlots (field : ThinFrameField) : Fin 4 ↪ Fin 7 :=
  ⟨![Fin.castAdd 3 (thinFrameIndex field),4,5,6],by cases field <;> decide⟩

private def thinFrameStage : ThinFrameField → ThinFrameLabel
  | .graph => .finish
  | .request => .prefix .graph
  | .probes => .prefix .request
  | .threshold => .prefix .probes

private def thinFrameTag (field : ThinFrameField) :
    StackMachineTag ThinClassifierFrameSymbol ThinClassifierFrameSymbol ThinFrameClone.Λ ThinFrameLabel
      ThinFrameClone.σ (Option ThinClassifierFrameSymbol) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .clone field
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFrameDivider : ThinClassifierFrameSymbol := steinerGraphSeedEarlyDivider
private def thinFrameEnd : ThinClassifierFrameSymbol := steinerGraphSeedWordSymbol none

private def thinFrameInsert : ThinFrameField → ThinClassifierFrameWord
  | .threshold => [thinFrameEnd,thinFrameDivider]
  | .probes => [thinFrameDivider,thinFrameDivider]
  | _ => [thinFrameDivider]

private def thinFrameProgram : ThinFrameLabel → ThinFrameProgram
  | .prefix field =>
    let next := goto fun _ => ThinFrameLabel.clone field ThinFrameClone.main
    match field with
    | .threshold => push 6 (fun _ => thinFrameDivider) (push 6 (fun _ => thinFrameEnd) next)
    | .probes => push 6 (fun _ => thinFrameDivider) (push 6 (fun _ => thinFrameDivider) next)
    | _ => push 6 (fun _ => thinFrameDivider) next
  | .clone field phase => StackIndexEmbedding.statement (thinFrameSlots field)
      ((thinFrameTag field).returningStatement (thinFrameStage field) (ThinFrameClone.m phase))
  | .finish => halt

/-- Assemble a graph and request, full vertex probes, an empty sample,
and a clipped unary threshold from four separate tapes. -/
abbrev steinerUnaryThinClassifierFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := ThinClassifierFrameSymbol
  Λ := ThinFrameLabel
  σ := Option ThinClassifierFrameSymbol
  main := .prefix .threshold
  initialState := none
  m := thinFrameProgram

private abbrev ThinFrameHost := steinerUnaryThinClassifierFrameMachine
private abbrev ThinFrameFields := Fin 4 → ThinClassifierFrameWord

private def thinFrameTapes (fields : ThinFrameFields) (out : ThinClassifierFrameWord) (i : Fin 7) :
    ThinClassifierFrameWord :=
  Fin.addCases (m := 4) (n := 3) (motive := fun _ => ThinClassifierFrameWord) fields ![[],[],out] i

private def thinFrameCfg (stage : Option ThinFrameLabel) (fields : ThinFrameFields) (out : ThinClassifierFrameWord) :
    ThinFrameHost.Cfg := ⟨stage,none,thinFrameTapes fields out⟩

/-- Keep an existing suffix on the output tape before prepending the fields. -/
def steinerUnaryThinClassifierFrameStart (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (carry : List SteinerGraphSeedStartSymbol) : ThinFrameHost.Cfg :=
  thinFrameCfg (some ThinFrameHost.main) fields carry

/-- On halt, all four source tapes retain their exact contents. -/
def steinerUnaryThinClassifierFrameHalted (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (frame : List SteinerGraphSeedStartSymbol) : ThinFrameHost.Cfg := thinFrameCfg none fields frame

private abbrev ThinFrameRun (first last : ThinFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinFrameHost.step first (some last) ticks

private def thinFrameThen {first middle last : ThinFrameHost.Cfg} {a b : ℕ}
    (left : ThinFrameRun first middle a) (right : ThinFrameRun middle last b) : ThinFrameRun first last (a+b) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private theorem thinFrameSetOut (fields : ThinFrameFields) (old new : ThinClassifierFrameWord) :
    Function.update (thinFrameTapes fields old) 6 new = thinFrameTapes fields new := by
  funext i
  fin_cases i <;> rfl

private def thinFramePrefix (field : ThinFrameField) (fields : ThinFrameFields) (old : ThinClassifierFrameWord) :
    ThinFrameRun (thinFrameCfg (some (.prefix field)) fields old)
      (thinFrameCfg (some (.clone field ThinFrameClone.main)) fields (thinFrameInsert field++old)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (TM2.stepAux (thinFrameProgram (.prefix field)) none (thinFrameTapes fields old)) :
    Option ThinFrameHost.Cfg) = _
  cases field <;> simp only [thinFrameProgram,TM2.stepAux,thinFrameTapes,thinFrameInsert,List.cons_append,
    List.nil_append,thinFrameSetOut] <;> rfl

private theorem thinFrameTapes_outside (fields : ThinFrameFields) (old new : ThinClassifierFrameWord)
    (i : Fin 7) (outside : i≠6) : thinFrameTapes fields old i = thinFrameTapes fields new i := by
  fin_cases i <;> first | rfl | exact (outside rfl).elim

private theorem thinFrameMount (field : ThinFrameField) (fields : ThinFrameFields) (old new : ThinClassifierFrameWord) :
    StackIndexEmbedding.tapesAt (thinFrameSlots field) ![fields (thinFrameIndex field),[],[],new]
      (thinFrameTapes fields old) = thinFrameTapes fields new := by
  funext port
  by_cases found : ∃ j, thinFrameSlots field j = port
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i
    · change fields (thinFrameIndex field) = thinFrameTapes fields new (Fin.castAdd 3 (thinFrameIndex field))
      simp only [thinFrameTapes,Fin.addCases_left]
    · rfl
    · rfl
    · rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i same => found ⟨i,same⟩)]
    exact thinFrameTapes_outside fields old new port (fun atEnd => found ⟨3,atEnd.symm⟩)

private theorem thinFrameCloneMounted (field : ThinFrameField) (fields : ThinFrameFields)
    (base payload : ThinClassifierFrameWord) (cfg : ThinFrameClone.Cfg) (phase : ThinFrameLabel)
    (label : ((thinFrameTag field).returningConfiguration (thinFrameStage field) cfg).l=some phase)
    (reg : cfg.var=none) (chart : cfg.stk = ![fields (thinFrameIndex field),[],[],payload]) :
    StackIndexEmbedding.mountedReturn (thinFrameSlots field) (thinFrameTag field) (thinFrameStage field)
      (thinFrameTapes fields base) cfg = thinFrameCfg (some phase) fields payload := by
  change (⟨((thinFrameTag field).returningConfiguration (thinFrameStage field) cfg).l,cfg.var,
    StackIndexEmbedding.tapesAt (thinFrameSlots field) (fun i => (cfg.stk i).map id) (thinFrameTapes fields base)⟩ :
      ThinFrameHost.Cfg) = _
  simp only [List.map_id]
  rw [label,reg,chart,thinFrameMount]
  rfl

private noncomputable def thinFrameCloneRun (field : ThinFrameField) (fields : ThinFrameFields)
    (tail : ThinClassifierFrameWord) :
    let word := fields (thinFrameIndex field)
    ThinFrameRun (thinFrameCfg (some (.clone field ThinFrameClone.main)) fields tail)
      (thinFrameCfg (some (thinFrameStage field)) fields (word++tail)) (3*word.length+3) := by
  intro word
  let first := steinerStackWordCloneStart word tail
  let last := steinerStackWordCloneHalted word tail
  have lifted := StackIndexEmbedding.mountedReturn_run (thinFrameSlots field) (thinFrameTag field)
    (thinFrameStage field) (thinFrameTapes fields tail) (base := ThinFrameClone.m) (host := thinFrameProgram)
    (fun _ => rfl) (steinerStackWordClone_run word tail)
  rw [thinFrameCloneMounted field fields tail tail first (.clone field ThinFrameClone.main) rfl rfl rfl,
    thinFrameCloneMounted field fields tail (word++tail) last (thinFrameStage field) rfl rfl rfl] at lifted
  exact lifted

private noncomputable def thinFrameFieldRun (field : ThinFrameField) (fields : ThinFrameFields)
    (old : ThinClassifierFrameWord) :
    ThinFrameRun (thinFrameCfg (some (.prefix field)) fields old)
      (thinFrameCfg (some (thinFrameStage field)) fields (fields (thinFrameIndex field)++thinFrameInsert field++old))
      (3*(fields (thinFrameIndex field)).length+4) := by
  simpa only [List.append_assoc,Nat.add_comm 1,Nat.add_assoc] using
    thinFrameThen (thinFramePrefix field fields old) (thinFrameCloneRun field fields (thinFrameInsert field++old))

/-- The output chart includes the exact graph, request, probes, empty sample,
cutoff, and untouched suffix in the classifier's wire format. -/
def steinerUnaryThinClassifierFrameWord (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (carry : List SteinerGraphSeedStartSymbol) : List SteinerGraphSeedStartSymbol :=
  fields 0 ++ thinFrameDivider :: (fields 1 ++ thinFrameDivider ::
    (fields 2 ++ thinFrameDivider :: thinFrameDivider :: (fields 3 ++ thinFrameEnd :: thinFrameDivider :: carry)))

/-- The native assembler makes three linear scans of each reusable field. -/
noncomputable def steinerUnaryThinClassifierFrameMachine_run
    (fields : Fin 4 → List SteinerGraphSeedStartSymbol) (carry : List SteinerGraphSeedStartSymbol) :
    ThinFrameRun (steinerUnaryThinClassifierFrameStart fields carry)
      (steinerUnaryThinClassifierFrameHalted fields (steinerUnaryThinClassifierFrameWord fields carry))
      (3*((fields 0).length+(fields 1).length+(fields 2).length+(fields 3).length)+17) := by
  let threshold := fields 3 ++ thinFrameEnd :: thinFrameDivider :: carry
  let probes := fields 2 ++ thinFrameDivider :: thinFrameDivider :: threshold
  let request := fields 1 ++ thinFrameDivider :: probes
  let output := fields 0 ++ thinFrameDivider :: request
  have a := thinFrameFieldRun .threshold fields carry
  have b := thinFrameFieldRun .probes fields threshold
  have c := thinFrameFieldRun .request fields probes
  have d := thinFrameFieldRun .graph fields request
  have finish : ThinFrameRun (thinFrameCfg (some .finish) fields output) (thinFrameCfg none fields output) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  simp only [thinFrameIndex,thinFrameInsert,List.append_assoc,List.cons_append,List.nil_append,
    thinFrameStage] at a b c d
  have both := thinFrameThen (thinFrameThen (thinFrameThen (thinFrameThen a b) c) d) finish
  have clock : 3*(fields 3).length+4+(3*(fields 2).length+4)+(3*(fields 1).length+4)+(3*(fields 0).length+4)+1 =
      3*((fields 0).length+(fields 1).length+(fields 2).length+(fields 3).length)+17 := by omega
  simpa only [steinerUnaryThinClassifierFrameStart,steinerUnaryThinClassifierFrameHalted,
    steinerUnaryThinClassifierFrameWord,clock,output,request,probes,threshold] using both

/-- Use the original graph and request, all vertex probes and the already clipped cutoff. -/
def steinerUnaryThinClassifierFrameFields {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) : Fin 4 → List SteinerGraphSeedStartSymbol :=
  ![steinerUnaryOriginalLateGraph graph,steinerUnaryOriginalLateDemand demand,
    encodeSteinerUnaryIntervalVertexSummary (List.finRange n),
    List.replicate (min threshold n) (steinerGraphSeedWordSymbol (some true))]

/-- The assembler's output is exactly the input of the checked original-graph classifier. -/
theorem steinerUnaryThinClassifierFrameWord_eq {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (carry : List SteinerGraphSeedStartSymbol) :
    steinerUnaryThinClassifierFrameWord (steinerUnaryThinClassifierFrameFields graph demand threshold) carry =
      encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry := by
  let graphWord := steinerUnaryOriginalLateGraph graph
  let endpoints := steinerUnaryOriginalLateDemand demand
  let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let tallies := List.replicate (min threshold n) (steinerGraphSeedWordSymbol (some true))
  change graphWord++thinFrameDivider::(endpoints++thinFrameDivider::
    (probes++thinFrameDivider::thinFrameDivider::(tallies++thinFrameEnd::thinFrameDivider::carry))) =
    graphWord++thinFrameDivider::(endpoints++thinFrameDivider::
      (probes++thinFrameDivider::thinFrameDivider::((tallies++[thinFrameEnd])++thinFrameDivider::carry)))
  rw [List.append_assoc,List.singleton_append]


private theorem thinFrameWord_length (fields : ThinFrameFields) :
    (steinerUnaryThinClassifierFrameWord fields []).length =
      (fields 0).length+(fields 1).length+(fields 2).length+(fields 3).length+6 := by
  simp only [steinerUnaryThinClassifierFrameWord,List.length_append,List.length_cons,List.length_nil]
  omega

/-- The assembled classifier input has a polynomial transition bound in the
dimension and original arc-row count, with the cutoff already in clipped form. -/
noncomputable def steinerUnaryThinClassifierFrameOriginal_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (carry : List SteinerGraphSeedStartSymbol) :
    let fields := steinerUnaryThinClassifierFrameFields graph demand threshold
    ThinFrameRun (steinerUnaryThinClassifierFrameStart fields carry)
      (steinerUnaryThinClassifierFrameHalted fields
        (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry))
      (3*(2*n*(graph.length+n)+4*n+8)+17) := by
  intro fields
  have run := steinerUnaryThinClassifierFrameMachine_run fields carry
  rw [steinerUnaryThinClassifierFrameWord_eq graph demand threshold carry] at run
  have bound := steinerUnaryStandaloneThinClassifier_prefix_length graph demand threshold
  rw [← steinerUnaryThinClassifierFrameWord_eq graph demand threshold []] at bound
  rw [thinFrameWord_length] at bound
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (fields 0).length+(fields 1).length+(fields 2).length+(fields 3).length+6 ≤
    2*n*(graph.length+n)+4*n+8 at bound
  omega

end OnlineReachabilityPreservers
