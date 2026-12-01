import OnlineReachabilityPreservers.SteinerUnaryThinLiveSolveMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Open the first thin service record and expose its fallback decision while preserving the continuation. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinServiceRecordSymbol := SteinerThinTraceSymbol
private abbrev ThinServiceRecordWord := List ThinServiceRecordSymbol
private abbrev ThinServiceRecordPorts := Fin 5
private instance : Fintype ThinServiceRecordSymbol := steinerUnaryThinTraceMachine.Γk₀Fin
private instance : DecidableEq ThinServiceRecordSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private instance : Inhabited ThinServiceRecordSymbol := ⟨Sum.inl ()⟩
private def thinServiceRecordFlag (miss : Bool) : ThinServiceRecordSymbol := Sum.inr (steinerGraphSeedWordSymbol (some miss))
private def thinServiceRecordDivider : ThinServiceRecordSymbol := Sum.inr steinerGraphSeedEarlyDivider
private def thinServiceRecordTally : ThinServiceRecordSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def thinServiceRecordEnd : ThinServiceRecordSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def thinServiceRecordArcs {n : ℕ} (arcs : List (Fin n × Fin n)) : ThinServiceRecordWord :=
  (encodeSteinerUnaryCutRowStream arcs).map Sum.inr

/-- A native service record consists of one miss bit, an arc stream and the cut count. -/
def encodeSteinerUnaryThinServiceRecord {n : ℕ} (miss : Bool) (arcs : List (Fin n × Fin n)) (cuts : ℕ) :
    ThinServiceRecordWord :=
  thinServiceRecordFlag miss::(thinServiceRecordArcs arcs++thinServiceRecordDivider::
    (List.replicate cuts thinServiceRecordTally++[thinServiceRecordEnd]))

/-- The record actually emitted by the live solver has precisely this form. -/
theorem steinerUnaryThinLiveRecord_frame {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (updated : List (List Bool) × ℕ) (demand : Fin n × Fin n) :
    steinerUnaryThinLiveRecord samples factor updated demand=
      encodeSteinerUnaryThinServiceRecord (steinerThinRoundedServiceFlag samples factor updated.1 demand.1 demand.2)
        (steinerThinRoundedSampleArcs samples factor updated.1) updated.2 := by
  unfold steinerUnaryThinLiveRecord
  rw [steinerUnaryThinRoundedServiceAnswer_arcs]
  simp only [encodeSteinerUnaryThinServiceRecord,thinServiceRecordFlag,thinServiceRecordArcs,thinServiceRecordDivider,
    thinServiceRecordEnd,thinServiceRecordTally,List.cons_append,List.map_cons,List.map_append,
    List.map_replicate,List.map_nil]

private inductive ThinServiceRecordLabel where
  | next | arcs | cuts
  deriving DecidableEq

private instance : Fintype ThinServiceRecordLabel where
  elems := {.next,.arcs,.cuts}
  complete stage := by cases stage <;> decide

private abbrev ThinServiceRecordRegister := Option ThinServiceRecordSymbol
private abbrev ThinServiceRecordCode :=
  StackMachineTag.Program ThinServiceRecordPorts ThinServiceRecordSymbol ThinServiceRecordLabel ThinServiceRecordRegister

private def thinServiceRecordReadArcs :
    StackPrefixMove ThinServiceRecordPorts ThinServiceRecordSymbol ThinServiceRecordLabel ThinServiceRecordRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinServiceRecordDivider
  insert := []
  again := .arcs
  after := some .cuts
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinServiceRecordReadCuts :
    StackPrefixMove ThinServiceRecordPorts ThinServiceRecordSymbol ThinServiceRecordLabel ThinServiceRecordRegister where
  source := 0
  destination := 2
  apart := by decide
  delimiter := some thinServiceRecordEnd
  insert := []
  again := .cuts
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinServiceRecordProgram : ThinServiceRecordLabel → ThinServiceRecordCode
  | .next => pop 0 (fun _ seen => seen) <|
      branch Option.isSome
        (push 3 (fun r => r.getD default) (load (fun _ => none) (goto fun _ => .arcs)))
        (load (fun _ => none) halt)
  | .arcs => thinServiceRecordReadArcs.code
  | .cuts => thinServiceRecordReadCuts.code

/-- Read one actual miss flag and two delimited fields, then return at the next record boundary. -/
abbrev steinerUnaryThinServiceRecordMachine : FinTM2 where
  K := ThinServiceRecordPorts
  k₀ := 0
  k₁ := 3
  Γ _ := ThinServiceRecordSymbol
  Λ := ThinServiceRecordLabel
  σ := ThinServiceRecordRegister
  main := .next
  initialState := none
  m := thinServiceRecordProgram

private abbrev ThinServiceRecordHost := steinerUnaryThinServiceRecordMachine
private def thinServiceRecordTapes (pending arcs cuts flag carry : ThinServiceRecordWord) :
    ThinServiceRecordPorts → ThinServiceRecordWord := ![pending,arcs,cuts,flag,carry]
private def thinServiceRecordCfg (state : Option ThinServiceRecordLabel) (pending arcs cuts flag carry : ThinServiceRecordWord) :
    ThinServiceRecordHost.Cfg := ⟨state,none,thinServiceRecordTapes pending arcs cuts flag carry⟩
private abbrev ThinServiceRecordRun (first last : ThinServiceRecordHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinServiceRecordHost.step first (some last) ticks

/-- The next record starts on tape zero, with an independent continuation on tape four. -/
def steinerUnaryThinServiceRecordStart (pending carry : ThinServiceRecordWord) : ThinServiceRecordHost.Cfg :=
  thinServiceRecordCfg (some .next) pending [] [] [] carry

/-- The miss flag is kept apart from the archived rounded arcs, cuts and unread records. -/
def steinerUnaryThinServiceRecordHalted (pending arcs cuts flag carry : ThinServiceRecordWord) : ThinServiceRecordHost.Cfg :=
  thinServiceRecordCfg none pending arcs cuts flag carry

private def thinServiceRecordThen {first middle last : ThinServiceRecordHost.Cfg} {x y : ℕ}
    (before : ThinServiceRecordRun first middle x) (after : ThinServiceRecordRun middle last y) :
    ThinServiceRecordRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinServiceRecordReadFlag (flag : ThinServiceRecordSymbol) (body carry : ThinServiceRecordWord) :
    ThinServiceRecordRun (steinerUnaryThinServiceRecordStart (flag::body) carry)
      (thinServiceRecordCfg (some .arcs) body [] [] [flag] carry) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinServiceRecordProgram .next) none (thinServiceRecordTapes (flag::body) [] [] [] carry))=_
  have written : Function.update (Function.update (thinServiceRecordTapes (flag::body) [] [] [] carry) 0 body) 3 [flag]=
      thinServiceRecordTapes body [] [] [flag] carry := by
    funext i
    fin_cases i <;> rfl
  change (some ⟨some ThinServiceRecordLabel.arcs,none,Function.update
    (Function.update (thinServiceRecordTapes (flag::body) [] [] [] carry) 0 body) 3 [flag]⟩ : Option ThinServiceRecordHost.Cfg)=_
  rw [written]
  rfl

/-- An empty record tape returns in one step with the other tapes untouched. -/
def steinerUnaryThinServiceRecordMachine_empty (carry : ThinServiceRecordWord) :
    ThinServiceRecordRun (steinerUnaryThinServiceRecordStart [] carry) (steinerUnaryThinServiceRecordHalted [] [] [] [] carry) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinServiceRecordProgram .next) none (thinServiceRecordTapes [] [] [] [] carry))=_
  have unchanged : Function.update (thinServiceRecordTapes [] [] [] [] carry) 0 []=thinServiceRecordTapes [] [] [] [] carry :=
    Function.update_eq_self _ _
  change (some ⟨none,none,Function.update (thinServiceRecordTapes [] [] [] [] carry) 0 []⟩ :
    Option ThinServiceRecordHost.Cfg)=_
  rw [unchanged]
  rfl

private theorem thinServiceRecordArcSymbol {n : ℕ} (arcs : List (Fin n × Fin n))
    (symbol : ThinServiceRecordSymbol) (present : symbol∈thinServiceRecordArcs arcs) :
    thinServiceRecordReadArcs.accept (some symbol)=true := by
  simp only [thinServiceRecordArcs,encodeSteinerUnaryCutRowStream,List.map_map,List.mem_map,Function.comp_def] at present
  obtain ⟨bit,_,rfl⟩ := present
  rfl

/-- Open the exact next record in time equal to its serialized length. -/
def steinerUnaryThinServiceRecordMachine_run {n : ℕ} (miss : Bool) (arcs : List (Fin n × Fin n)) (cuts : ℕ)
    (pending carry : ThinServiceRecordWord) :
    let frame := encodeSteinerUnaryThinServiceRecord miss arcs cuts
    ThinServiceRecordRun (steinerUnaryThinServiceRecordStart (frame++pending) carry)
      (steinerUnaryThinServiceRecordHalted pending (thinServiceRecordArcs arcs).reverse
        (List.replicate cuts thinServiceRecordTally) [thinServiceRecordFlag miss] carry) frame.length := by
  intro frame
  let rows := thinServiceRecordArcs arcs
  let count := List.replicate cuts thinServiceRecordTally
  let flag := [thinServiceRecordFlag miss]
  let afterArcs := count++thinServiceRecordEnd::pending
  let body := rows++thinServiceRecordDivider::afterArcs
  have shape : frame++pending=thinServiceRecordFlag miss::body := by
    simp only [frame,encodeSteinerUnaryThinServiceRecord,rows,count,body,afterArcs,List.cons_append,List.append_assoc,List.nil_append]
  rw [shape]
  have header := thinServiceRecordReadFlag (thinServiceRecordFlag miss) body carry
  let first := thinServiceRecordTapes body [] [] flag carry
  let middle := thinServiceRecordTapes afterArcs rows.reverse [] flag carry
  have moved := thinServiceRecordReadArcs.run (host := thinServiceRecordProgram) rfl rows
    (thinServiceRecordDivider::afterArcs) first rfl (fun symbol mem => thinServiceRecordArcSymbol arcs symbol mem) rfl
  have arrow : thinServiceRecordReadArcs.afterTapes rows (thinServiceRecordDivider::afterArcs) first=middle := by
    simp only [StackPrefixMove.afterTapes,thinServiceRecordReadArcs,List.nil_append,List.tail_cons]
    change Function.update (Function.update first 1 (rows.reverse++[])) 0 afterArcs=middle
    simp only [List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [arrow] at moved
  change ThinServiceRecordRun (thinServiceRecordCfg (some .arcs) body [] [] flag carry)
    (thinServiceRecordCfg (some .cuts) afterArcs rows.reverse [] flag carry) _ at moved
  have finish := thinServiceRecordReadCuts.runUnary (host := thinServiceRecordProgram) rfl thinServiceRecordTally cuts
    (thinServiceRecordEnd::pending) middle rfl rfl rfl
  have last : thinServiceRecordReadCuts.afterTapes count (thinServiceRecordEnd::pending) middle=
      thinServiceRecordTapes pending rows.reverse count flag carry := by
    simp only [StackPrefixMove.afterTapes,thinServiceRecordReadCuts,List.nil_append,List.tail_cons]
    change Function.update (Function.update middle 2 (count.reverse++[])) 0 pending=_
    simp only [List.append_nil,count,List.reverse_replicate]
    funext i
    fin_cases i <;> rfl
  change ThinServiceRecordRun _ ⟨none,none,thinServiceRecordReadCuts.afterTapes count (thinServiceRecordEnd::pending) middle⟩ _ at finish
  rw [last] at finish
  have run := thinServiceRecordThen (thinServiceRecordThen header moved) finish
  have cost : 1+(rows.length+1)+(cuts+1)=frame.length := by
    simp only [frame,encodeSteinerUnaryThinServiceRecord,rows,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega
  rw [← cost]
  exact run

end OnlineReachabilityPreservers
