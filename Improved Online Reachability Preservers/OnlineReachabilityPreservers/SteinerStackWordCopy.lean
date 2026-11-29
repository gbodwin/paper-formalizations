import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Copy a complete stack word while preserving its source. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The source is scanned into a scratch tape and a destination, then restored. -/
structure StackWordCopy (K A L S : Type) where
  source : K
  scratch : K
  destination : K
  source_scratch : source ≠ scratch
  source_destination : source ≠ destination
  scratch_destination : scratch ≠ destination
  scan : L
  restore : L
  after : Option L
  initial : S
  record : Option A → S
  read : S → Option A
  read_record : ∀ symbol, read (record symbol) = symbol

namespace StackWordCopy

variable {K A L S : Type} [DecidableEq K] [DecidableEq A] [Inhabited A]

variable (part : StackWordCopy K A L S) {host : L → StackMachineTag.Program K A L S}

/-- Every present symbol is pushed onto both the scratch tape and the destination. -/
def scanCode : StackMachineTag.Program K A L S :=
  pop part.source (fun _ seen => part.record seen) <|
    branch (fun register => (part.read register).isSome)
      (push part.scratch (fun register => (part.read register).getD default) <|
        push part.destination (fun register => (part.read register).getD default) <|
          load (fun _ => part.initial) (goto fun _ => part.scan))
      (load (fun _ => part.initial) (goto fun _ => part.restore))

/-- Reverse the scratch tape back onto the source, leaving the scratch tape vacant. -/
def restorePart : StackPrefixMove K A L S where
  source := part.scratch
  destination := part.source
  apart := part.source_scratch.symm
  delimiter := none
  insert := []
  again := part.restore
  after := part.after
  initial := part.initial
  record := part.record
  read := part.read
  read_record := part.read_record

private def scanTapes (tapes : K → List A) (word copied output : List A) : K → List A :=
  Function.update (Function.update (Function.update tapes part.source word) part.scratch copied) part.destination output

private def cfg (state : Option L) (tapes : K → List A) : TM2.Cfg (fun _ : K => A) L S :=
  ⟨state,part.initial,tapes⟩

omit [DecidableEq A] in
private theorem scanOne (on : host part.scan = part.scanCode) (value : A)
    (rest copied output : List A) (tapes : K → List A) :
    TM2.step host (part.cfg (some part.scan) (part.scanTapes tapes (value::rest) copied output)) =
      some (part.cfg (some part.scan) (part.scanTapes tapes rest (value::copied) (value::output))) := by
  change some (TM2.stepAux (host part.scan) part.initial (part.scanTapes tapes (value::rest) copied output)) = _
  simp only [on,scanCode,scanTapes,TM2.stepAux,part.read_record,Function.update_of_ne part.source_destination,
    Function.update_of_ne part.source_scratch,Function.update_of_ne part.scratch_destination,
    Function.update_of_ne part.scratch_destination.symm,Function.update_of_ne part.source_scratch.symm,
    Function.update_self,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  congr 2
  funext slot
  by_cases source : slot = part.source
  · subst slot
    simp [part.source_scratch,part.source_destination]
  by_cases scratch : slot = part.scratch
  · subst slot
    simp [part.scratch_destination]
  by_cases destination : slot = part.destination
  · subst slot
    simp [part.source_destination.symm]
  simp [source,scratch,destination]

omit [DecidableEq A] in
private theorem scanDone (on : host part.scan = part.scanCode) (copied output : List A) (tapes : K → List A) :
    TM2.step host (part.cfg (some part.scan) (part.scanTapes tapes [] copied output)) =
      some (part.cfg (some part.restore) (part.scanTapes tapes [] copied output)) := by
  change some (TM2.stepAux (host part.scan) part.initial (part.scanTapes tapes [] copied output)) = _
  have shape : part.scanTapes tapes [] copied output part.source = [] := by
    simp [scanTapes,part.source_scratch,part.source_destination]
  have same : Function.update (part.scanTapes tapes [] copied output) part.source [] =
      part.scanTapes tapes [] copied output :=
    (congrArg (Function.update (part.scanTapes tapes [] copied output) part.source) shape.symm).trans
      (Function.update_eq_self _ _)
  simp only [on,scanCode,TM2.stepAux,shape,List.head?_nil,List.tail_nil,part.read_record,Option.isSome_none,
    Bool.cond_false,same]
  rfl

private def single {first last : TM2.Cfg (fun _ : K => A) L S}
    (step : TM2.step host first = some last) :
    EvalsToInTime (TM2.step host) first (some last) 1 := ⟨⟨1,step⟩,le_rfl⟩

private def scanRun (on : host part.scan = part.scanCode) (word copied output : List A) (tapes : K → List A) :
    EvalsToInTime (TM2.step host)
      (part.cfg (some part.scan) (part.scanTapes tapes word copied output))
      (some (part.cfg (some part.restore) (part.scanTapes tapes [] (word.reverse++copied) (word.reverse++output))))
      (word.length+1) := by
  induction word generalizing copied output with
  | nil => simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using single (part.scanDone on copied output tapes)
  | cons value rest ih =>
    have one := single (part.scanOne on value rest copied output tapes)
    have more := ih (value::copied) (value::output)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm]
      using EvalsToInTime.trans _ _ _ _ _ _ one more

/-- Copy a whole word in two scans. Only the destination differs at the end. -/
def run (scanOn : host part.scan = part.scanCode) (restoreOn : host part.restore = part.restorePart.code)
    (word : List A) (tapes : K → List A) (source : tapes part.source = word) (vacant : tapes part.scratch = []) :
    EvalsToInTime (TM2.step host) ⟨some part.scan,part.initial,tapes⟩
      (some ⟨part.after,part.initial,Function.update tapes part.destination (word.reverse++tapes part.destination)⟩)
      (2*word.length+2) := by
  let output := word.reverse++tapes part.destination
  let middle := part.scanTapes tapes [] word.reverse output
  have beginTapes : part.scanTapes tapes word [] (tapes part.destination) = tapes := by
    rw [← source,← vacant]
    simp [scanTapes,Function.update_eq_self]
  have scan := part.scanRun scanOn word [] (tapes part.destination) tapes
  rw [beginTapes,List.append_nil] at scan
  have scratch : middle part.scratch = word.reverse := by
    simp [middle,scanTapes,part.scratch_destination]
  have empty : middle part.source = [] := by
    simp [middle,scanTapes,part.source_scratch,part.source_destination]
  have restore := part.restorePart.runAll restoreOn word.reverse middle scratch rfl
  have restored : part.restorePart.afterTapes word.reverse [] middle = Function.update tapes part.destination output := by
    simp only [StackPrefixMove.afterTapes,restorePart,List.nil_append,List.reverse_reverse,empty,List.append_nil,List.tail_nil]
    funext slot
    by_cases atSource : slot = part.source
    · subst slot
      simp [part.source_scratch,part.source_destination,source]
    by_cases atScratch : slot = part.scratch
    · subst slot
      simp [part.scratch_destination,vacant]
    by_cases atDestination : slot = part.destination
    · subst slot
      simp [middle,scanTapes,part.scratch_destination.symm,part.source_destination.symm]
    simp [middle,scanTapes,atSource,atScratch,atDestination]
  rw [restored,List.length_reverse] at restore
  have both := EvalsToInTime.trans _ _ _ _ _ _ scan restore
  simpa only [cfg,restorePart,show word.length+1+(word.length+1) = 2*word.length+2 by omega] using both

end StackWordCopy
end OnlineReachabilityPreservers
