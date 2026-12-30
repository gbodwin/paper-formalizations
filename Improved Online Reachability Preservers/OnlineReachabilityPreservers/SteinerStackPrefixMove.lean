import OnlineReachabilityPreservers.SteinerStackTagging

/-! Transfer a stack prefix, stopping at a delimiter or at the empty stack. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Fixed tape ports, labels and register access for a native prefix transfer. -/
structure StackPrefixMove (K A L S : Type) where
  source : K
  destination : K
  apart : source ≠ destination
  delimiter : Option A
  insert : List A
  again : L
  after : Option L
  initial : S
  record : Option A → S
  read : S → Option A
  read_record : ∀ symbol, read (record symbol) = symbol

namespace StackPrefixMove

variable {K A L S : Type} [DecidableEq K] [DecidableEq A] [Inhabited A]

private def pushPrefix (slot : K) : List A → StackMachineTag.Program K A L S → StackMachineTag.Program K A L S
  | [], continuation => continuation
  | value :: rest, continuation => pushPrefix slot rest (push slot (fun _ => value) continuation)

/-- Copy every present symbol up to the fixed delimiter. -/
def accept (part : StackPrefixMove K A L S) (seen : Option A) : Bool :=
  match seen with
  | none => false
  | some value => decide (some value ≠ part.delimiter)

/-- Each transition reads the source head. A delimiter ends the transfer and adds the requested prefix. -/
def code (part : StackPrefixMove K A L S) : StackMachineTag.Program K A L S :=
  pop part.source (fun _ seen => part.record seen) <|
    branch (fun register => part.accept (part.read register))
      (push part.destination (fun register => (part.read register).getD default) <|
        load (fun _ => part.initial) (goto fun _ => part.again))
      (pushPrefix part.destination part.insert <|
        load (fun _ => part.initial) (part.after.elim halt fun label => goto fun _ => label))

/-- The prefix is transferred in reverse order, with its boundary consumed. -/
def afterTapes (part : StackPrefixMove K A L S) (word boundary : List A) (tapes : K → List A) : K → List A :=
  Function.update (Function.update tapes part.destination (part.insert ++ word.reverse ++ tapes part.destination))
    part.source boundary.tail

private def configuration (part : StackPrefixMove K A L S) (label : Option L) (tapes : K → List A) :
    TM2.Cfg (fun _ : K => A) L S := ⟨label,part.initial,tapes⟩

omit [DecidableEq A] [Inhabited A] in
private theorem pushPrefix_run (slot : K) (word : List A) (rest : StackMachineTag.Program K A L S)
    (register : S) (tapes : K → List A) :
    TM2.stepAux (pushPrefix slot word rest) register tapes =
      TM2.stepAux rest register (Function.update tapes slot (word ++ tapes slot)) := by
  induction word generalizing rest with
  | nil => simp only [pushPrefix,List.nil_append,Function.update_eq_self]
  | cons value word ih =>
    rw [pushPrefix,ih]
    simp only [TM2.stepAux,Function.update_self,Function.update_idem,List.cons_append]

variable (part : StackPrefixMove K A L S) {host : L → StackMachineTag.Program K A L S}

private theorem stepOne (on : host part.again = part.code) (value : A) (allowed : part.accept (some value) = true)
    (rest old : List A) (tapes : K → List A) :
    TM2.step host
      (part.configuration (some part.again) (Function.update (Function.update tapes part.destination old)
        part.source (value :: rest))) =
      some (part.configuration (some part.again) (Function.update
        (Function.update tapes part.destination (value :: old)) part.source rest)) := by
  change some (TM2.stepAux (host part.again) part.initial
    (Function.update (Function.update tapes part.destination old) part.source (value :: rest))) = _
  simp only [on,code,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
    part.read_record,allowed,Bool.cond_true,Option.getD_some,Function.update_of_ne part.apart.symm,
    Function.update_comm part.apart]
  rfl

private theorem stepDone (on : host part.again = part.code) (boundary old : List A)
    (stop : part.accept boundary.head? = false) (tapes : K → List A) :
    TM2.step host
      (part.configuration (some part.again) (Function.update (Function.update tapes part.destination old)
        part.source boundary)) =
      some (part.configuration part.after (Function.update
        (Function.update tapes part.destination (part.insert ++ old)) part.source boundary.tail)) := by
  change some (TM2.stepAux (host part.again) part.initial
    (Function.update (Function.update tapes part.destination old) part.source boundary)) = _
  simp only [on,code,TM2.stepAux,Function.update_self,Function.update_idem,part.read_record,stop,Bool.cond_false,
    pushPrefix_run,Function.update_of_ne part.apart.symm,Function.update_comm part.apart]
  cases part.after <;> rfl

private def single {first last : TM2.Cfg (fun _ : K => A) L S}
    (step : TM2.step host first = some last) :
    EvalsToInTime (TM2.step host) first (some last) 1 := ⟨⟨1,step⟩,le_rfl⟩

private def evaluation (on : host part.again = part.code) (word boundary old : List A) (tapes : K → List A)
    (allowed : ∀ value ∈ word, part.accept (some value) = true)
    (stop : part.accept boundary.head? = false) :
    EvalsToInTime (TM2.step host)
      (part.configuration (some part.again) (Function.update (Function.update tapes part.destination old)
        part.source (word ++ boundary)))
      (some (part.configuration part.after (Function.update
        (Function.update tapes part.destination (part.insert ++ word.reverse ++ old)) part.source boundary.tail)))
      (word.length+1) := by
  induction word generalizing old with
  | nil =>
    simpa only [List.nil_append,List.reverse_nil,List.append_nil,List.length_nil,Nat.zero_add] using
      (single (part.stepDone on boundary old stop tapes))
  | cons value rest ih =>
    have one := single (part.stepOne on value (allowed value List.mem_cons_self) (rest ++ boundary) old tapes)
    have more := ih (value :: old) (fun symbol present => allowed symbol (List.mem_cons_of_mem value present))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ one more

/-- The transition count is one per copied symbol plus one to consume the boundary. -/
def run (on : host part.again = part.code) (word boundary : List A) (tapes : K → List A)
    (shape : tapes part.source = word ++ boundary)
    (allowed : ∀ value ∈ word, part.accept (some value) = true)
    (stop : part.accept boundary.head? = false) :
    EvalsToInTime (TM2.step host) ⟨some part.again,part.initial,tapes⟩
      (some ⟨part.after,part.initial,part.afterTapes word boundary tapes⟩) (word.length+1) := by
  have moved := part.evaluation on word boundary (tapes part.destination) tapes allowed stop
  rw [Function.update_eq_self,← shape,Function.update_eq_self] at moved
  exact moved

/-- With no delimiter, transfer the whole stack and leave the source empty. -/
def runAll (on : host part.again = part.code) (word : List A) (tapes : K → List A)
    (shape : tapes part.source = word) (delimiter : part.delimiter = none) :
    EvalsToInTime (TM2.step host) ⟨some part.again,part.initial,tapes⟩
      (some ⟨part.after,part.initial,part.afterTapes word [] tapes⟩) (word.length+1) := by
  have allowed (value : A) : part.accept (some value) = true := by simp [accept,delimiter]
  exact part.run on word [] tapes (by simpa only [List.append_nil] using shape) (fun value _ => allowed value) rfl

/-- Copy unary tallies while preserving the other tapes. -/
def runUnary (on : host part.again = part.code) (tally : A) (count : ℕ)
    (boundary : List A) (tapes : K → List A)
    (shape : tapes part.source = List.replicate count tally ++ boundary)
    (allowed : part.accept (some tally) = true) (stop : part.accept boundary.head? = false) :
    EvalsToInTime (TM2.step host) ⟨some part.again,part.initial,tapes⟩
      (some ⟨part.after,part.initial,part.afterTapes (List.replicate count tally) boundary tapes⟩) (count+1) := by
  have acceptTally (value : A) (present : value ∈ List.replicate count tally) : part.accept (some value) = true := by
    obtain rfl := List.eq_of_mem_replicate present
    exact allowed
  simpa only [List.length_replicate] using part.run on (List.replicate count tally) boundary tapes shape acceptTally stop

end StackPrefixMove
end OnlineReachabilityPreservers
