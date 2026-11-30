import DirectedFlowCutGap.AddressedCompactRetainedController
import DirectedFlowCutGap.AddressedCachedBootstrap
import DirectedFlowCutGap.AddressedGuardedRun

/-! Execute a fixed program with a compact cache on one extended heap.
The event accumulator records requests and emissions in literal order. -/
namespace DirectedFlowCutGap.AddressedCompactExecution

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Execution)
open AddressedCompactController (RepresentsStore Represents tick tick_spec)
open AddressedCachedBootstrap (emptyState)
open AddressedCompactReadback (Ready)

private def emptyStore : BinaryPayloadStore.Store := ⟨[],[]⟩

private def emptyTrie := BinaryPayloadTrie.ofStore emptyStore

private def emptyRoot := PreparedPayloadTrie.trieInto emptyTrie.tree PackedWordPairTable.empty

private def emptyExtent := PackedWordPairTable.word emptyTrie.next emptyRoot

def start {C : ℕ} (pc : Fin C) (tape : Bits) : Machine C × ℕ :=
  let physical : BitState 244 :=
    ⟨emptyExtent.heap,emptyExtent.next,⟨[],emptyRoot.root,[],emptyExtent.root⟩,[],0,tape⟩
  (⟨physical,[],[],⟨[],[],[],[]⟩,[],pc⟩,emptyExtent.operations+28)

theorem start_spec {C : ℕ} (pc : Fin C) (tape : Bits) :
    Represents (start pc tape).1 (emptyState pc tape) := by
  have root := PreparedPayloadTrie.trie_spec emptyTrie.tree PackedWordPairTable.empty_bound
  have extent := PackedWordPairTable.word_spec emptyTrie.next root.bound
  have kept : PayloadTrieReadProgram.Trie (eraseHeap emptyExtent.heap) (value emptyRoot.root) emptyTrie.tree := by
    obtain ⟨extra,union⟩ := extent.extension
    change emptyExtent.heap=emptyRoot.heap++extra at union
    rw [union,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend root.representation _
  have fits : ReusableAddressedHeap.Fits (start pc tape).1.physical := by
    refine ⟨extent.bound.next_value,le_rfl,extent.bound.next_width,extent.bound.heap_bound,?_,?_⟩
    · exact ⟨Nat.zero_le _,root.bound.root_width.trans extent.extension.length_le,Nat.zero_le _,extent.bound.root_width⟩
    · intro f found
      cases found
  have ready : Ready (start pc tape).1.physical emptyTrie := ⟨fits,extent.representation,kept⟩
  have empty := AddressedCompactAppend.empty emptyStore 0 rfl
  have store : RepresentsStore (start pc tape).1.physical [] [] := ⟨emptyTrie,emptyStore,
    CachedReferenceHeap.empty,ready,BinaryPayloadTrie.ofStore_represents emptyStore,empty,rfl⟩
  exact ⟨store,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def loop {C : ℕ} (p : Program C) :
    ℕ → Machine C → List Event → ℕ → Option (Execution C)
  | 0,m,events,paid => (tick p m).bind fun first =>
      if first.advanced then none else some ⟨first.state,events.reverse,paid+first.operations+8⟩
  | fuel+1,m,events,paid => (tick p m).bind fun first =>
      if first.advanced then
        loop p fuel first.state (first.events.reverse++events) (paid+first.operations+4*first.events.length+8)
      else some ⟨first.state,events.reverse,paid+first.operations+8⟩

def execute {C : ℕ} (p : Program C) (fuel : ℕ) (m : Machine C) : Option (Execution C) :=
  loop p fuel m [] 0

def Next {C : ℕ} (p : Program C) (next current : Machine C) : Prop :=
  ∃ step, tick p current=some step ∧ step.advanced=true ∧ step.state=next

abbrev ReadyMachine {C : ℕ} (p : Program C) := {m : Machine C // Acc (Next p) m}

private theorem lift_access {C : ℕ} (p : Program C) {m : Machine C} (h : Acc (Next p) m) :
    ∀ proof : Acc (Next p) m, Acc (fun u v : ReadyMachine p => Next p u.1 v.1) ⟨m,proof⟩ := by
  induction h with
  | intro m _ ih =>
    intro ready
    exact .intro _ (fun u step => ih u.1 step u.2)

instance {C : ℕ} (p : Program C) : WellFoundedRelation (ReadyMachine p) :=
  ⟨fun u v => Next p u.1 v.1,⟨fun v => lift_access p v.2 v.2⟩⟩

private def totalLoop {C : ℕ} (p : Program C) (ready : ReadyMachine p) (events : List Event) (paid : ℕ) :
    Option (Execution C) :=
  match inspected : tick p ready.1 with
  | none => none
  | some step =>
    if advanced : step.advanced=true then
      let progress : Next p step.state ready.1 := ⟨step,inspected,advanced,rfl⟩
      totalLoop p ⟨step.state,ready.2.inv progress⟩ (step.events.reverse++events)
        (paid+step.operations+4*step.events.length+8)
    else some ⟨step.state,events.reverse,paid+step.operations+8⟩
termination_by ready
decreasing_by exact progress

/-- Same compact machine operations without a computed runtime fuel value.
Lean erases the accessibility witness. -/
def executeTotal {C : ℕ} (p : Program C) (ready : ReadyMachine p) : Option (Execution C) :=
  totalLoop p ready [] 0

private abbrev RetainedMachine := AddressedCompactRetainedController.Machine
private abbrev retainedTick {C : ℕ} := @AddressedCompactRetainedController.tick C

private structure RetainedResult (C : ℕ) where
  state : RetainedMachine C
  events : List Event
  operations : ℕ

private def RetainedResult.freeze {C : ℕ} (result : RetainedResult C) : Execution C :=
  ⟨result.state.freeze,result.events,result.operations⟩

private def retainedLoop {C : ℕ} (p : Program C) :
    ℕ → RetainedMachine C → List Event → ℕ → Option (RetainedResult C)
  | 0,m,events,paid => (retainedTick p m).bind fun first =>
    if first.advanced then none else some ⟨first.state,events.reverse,paid+first.operations+8⟩
  | fuel+1,m,events,paid => (retainedTick p m).bind fun first =>
    if first.advanced then
      retainedLoop p fuel first.state (first.events.reverse++events) (paid+first.operations+4*first.events.length+8)
    else some ⟨first.state,events.reverse,paid+first.operations+8⟩

private theorem retainedLoop_eq {C : ℕ} (p : Program C) (fuel : ℕ) (m : RetainedMachine C)
    (events : List Event) (paid : ℕ) :
    (retainedLoop p fuel m events paid).map RetainedResult.freeze=loop p fuel m.freeze events paid := by
  induction fuel generalizing m events paid with
  | zero =>
    have agrees := AddressedCompactRetainedController.tick_eq p m
    change (retainedTick p m).map AddressedCompactRetainedController.Step.freeze=_ at agrees
    cases ran : retainedTick p m with
    | none =>
      have stop : tick p m.freeze=none := by simpa only [ran,Option.map_none] using agrees.symm
      simp only [retainedLoop,ran,loop,stop,Option.bind_none,Option.map_none]
    | some step =>
      have reached : tick p m.freeze=some step.freeze := by
        simpa only [ran,Option.map_some] using agrees.symm
      cases advanced : step.advanced <;>
        simp only [retainedLoop,ran,loop,reached,Option.bind_some,AddressedCompactRetainedController.Step.freeze,advanced,ite_true,
          Bool.false_eq_true,ite_false,Option.map_some,Option.map_none,RetainedResult.freeze]
  | succ fuel ih =>
    have agrees := AddressedCompactRetainedController.tick_eq p m
    change (retainedTick p m).map AddressedCompactRetainedController.Step.freeze=_ at agrees
    cases ran : retainedTick p m with
    | none =>
      have stop : tick p m.freeze=none := by simpa only [ran,Option.map_none] using agrees.symm
      simp only [retainedLoop,ran,loop,stop,Option.bind_none,Option.map_none]
    | some step =>
      have reached : tick p m.freeze=some step.freeze := by
        simpa only [ran,Option.map_some] using agrees.symm
      cases advanced : step.advanced with
      | false => simp only [retainedLoop,ran,loop,reached,Option.bind_some,AddressedCompactRetainedController.Step.freeze,advanced,
          Bool.false_eq_true,ite_false,Option.map_some,RetainedResult.freeze]
      | true => simp only [retainedLoop,ran,loop,reached,Option.bind_some,AddressedCompactRetainedController.Step.freeze,advanced,ite_true,ih]

private def executeCached {C : ℕ} (p : Program C) (fuel : ℕ) (m : Machine C) : Option (Execution C) :=
  (retainedLoop p fuel (AddressedCompactRetainedController.Machine.ofReference m) [] 0).map RetainedResult.freeze

/-- The compiled fuel-bounded loop retains one physical prefix cache. -/
@[csimp] theorem execute_compiler_eq : @execute = @executeCached := by
  funext C p fuel m
  simp only [executeCached,retainedLoop_eq,AddressedCompactRetainedController.Machine.freeze_ofReference,execute]

private def NextRetained {C : ℕ} (p : Program C) (after before : RetainedMachine C) : Prop :=
  ∃ step, retainedTick p before=some step ∧ step.advanced=true ∧ step.state=after

private theorem next_freeze {C : ℕ} {p : Program C} {after before : RetainedMachine C}
    (advanced : NextRetained p after before) : Next p after.freeze before.freeze := by
  obtain ⟨step,seen,advanced,rfl⟩ := advanced
  have check := AddressedCompactRetainedController.tick_eq p before
  change (retainedTick p before).map AddressedCompactRetainedController.Step.freeze=_ at check
  simp only [seen,Option.map_some] at check
  exact ⟨step.freeze,check.symm,advanced,rfl⟩

private theorem retained_accessible {C : ℕ} (p : Program C) {m : Machine C} (access : Acc (Next p) m) :
    ∀ (cached : RetainedMachine C), cached.freeze=m → Acc (NextRetained p) cached := by
  induction access with
  | intro m _ ih =>
    intro cached same
    refine Acc.intro _ ?_
    intro after next
    have reached := next_freeze next
    rw [same] at reached
    exact ih _ reached after rfl

private abbrev ReadyRetained {C : ℕ} (p : Program C) := {m : RetainedMachine C // Acc (NextRetained p) m}

private theorem retained_lift_access {C : ℕ} (p : Program C) {m : RetainedMachine C} (access : Acc (NextRetained p) m) :
    ∀ proof : Acc (NextRetained p) m, Acc (fun u v : ReadyRetained p => NextRetained p u.1 v.1) ⟨m,proof⟩ := by
  induction access with
  | intro m _ ih =>
    intro proof
    exact .intro _ (fun u step => ih u.1 step u.2)

private instance {C : ℕ} (p : Program C) : WellFoundedRelation (ReadyRetained p) :=
  ⟨fun u v => NextRetained p u.1 v.1,⟨fun v => retained_lift_access p v.2 v.2⟩⟩

private def retainedTotal {C : ℕ} (p : Program C) (ready : ReadyRetained p) (events : List Event) (paid : ℕ) :
    Option (RetainedResult C) :=
  match inspected : retainedTick p ready.1 with
  | none => none
  | some step =>
    if advanced : step.advanced=true then
      let progress : NextRetained p step.state ready.1 := ⟨step,inspected,advanced,rfl⟩
      retainedTotal p ⟨step.state,ready.2.inv progress⟩ (step.events.reverse++events)
        (paid+step.operations+4*step.events.length+8)
    else some ⟨step.state,events.reverse,paid+step.operations+8⟩
termination_by ready
decreasing_by exact progress

set_option maxHeartbeats 800000 in
private theorem retainedTotal_eq {C : ℕ} (p : Program C) {m : Machine C} (access : Acc (Next p) m) :
    ∀ (cached : RetainedMachine C) (_same : cached.freeze=m) (certificate : Acc (NextRetained p) cached)
      (events : List Event) (paid : ℕ),
      (retainedTotal p ⟨cached,certificate⟩ events paid).map RetainedResult.freeze =
        totalLoop p ⟨m,access⟩ events paid := by
  induction access with
  | intro m _ ih =>
    intro cached same certificate events paid
    subst m
    have agrees := AddressedCompactRetainedController.tick_eq p cached
    change (retainedTick p cached).map AddressedCompactRetainedController.Step.freeze=_ at agrees
    rw [retainedTotal]
    split
    next ran =>
      change retainedTick p cached=none at ran
      have stopped : tick p cached.freeze=none := by simpa only [ran,Option.map_none] using agrees.symm
      rw [totalLoop]
      split
      · rfl
      · rename_i old seen
        change tick p cached.freeze=some old at seen
        rw [stopped] at seen
        cases seen
    next step ran =>
      change retainedTick p cached=some step at ran
      have reached : tick p cached.freeze=some step.freeze := by
        simpa only [ran,Option.map_some] using agrees.symm
      by_cases advanced : step.advanced=true
      · have progress : Next p step.state.freeze cached.freeze := ⟨step.freeze,reached,advanced,rfl⟩
        rw [dite_eq_left advanced,totalLoop]
        split
        · rename_i stopped
          change tick p cached.freeze=none at stopped
          rw [reached] at stopped
          cases stopped
        · rename_i old seen
          change tick p cached.freeze=some old at seen
          have same : old=step.freeze := Option.some.inj (seen.symm.trans reached)
          subst old
          rw [dite_eq_left (show step.freeze.advanced=true from advanced)]
          exact ih _ progress step.state rfl _ _ _
      · rw [dite_eq_right advanced,totalLoop]
        split
        · rename_i stopped
          change tick p cached.freeze=none at stopped
          rw [reached] at stopped
          cases stopped
        · rename_i old seen
          change tick p cached.freeze=some old at seen
          have same : old=step.freeze := Option.some.inj (seen.symm.trans reached)
          subst old
          rw [dite_eq_right (show step.freeze.advanced≠true from advanced)]
          rfl

private def executeTotalCached {C : ℕ} (p : Program C) (ready : ReadyMachine p) : Option (Execution C) :=
  let cached := AddressedCompactRetainedController.Machine.ofReference ready.1
  let proof := retained_accessible p ready.2 cached (AddressedCompactRetainedController.Machine.freeze_ofReference ready.1)
  (retainedTotal p ⟨cached,proof⟩ [] 0).map RetainedResult.freeze

/-- The proof-erased compiled loop preserves the complete bounded model's
result and charge while retaining the physical cache across every step. -/
@[csimp] theorem executeTotal_compiler_eq : @executeTotal = @executeTotalCached := by
  funext C p ready
  exact (retainedTotal_eq p ready.2 _ (AddressedCompactRetainedController.Machine.freeze_ofReference ready.1) _ [] 0).symm

private theorem accessible_of_loop {C : ℕ} {p : Program C} {m : Machine C} {fuel paid : ℕ}
    {events : List Event} {result : Execution C} (ran : loop p fuel m events paid=some result) :
    Acc (Next p) m := by
  induction fuel generalizing m events paid result with
  | zero =>
    refine .intro _ ?_
    rintro next ⟨step,inspected,advanced,rfl⟩
    simp only [loop,inspected,Option.bind_some,advanced,ite_true,reduceCtorEq] at ran
  | succ fuel ih =>
    refine .intro _ ?_
    rintro next ⟨step,inspected,advanced,rfl⟩
    simp only [loop,inspected,Option.bind_some,advanced,ite_true] at ran
    exact ih ran

theorem ready_of_execute {C : ℕ} {p : Program C} {m : Machine C} {fuel : ℕ} {result : Execution C}
    (ran : execute p fuel m=some result) : Acc (Next p) m :=
  accessible_of_loop ran

private theorem totalLoop_matches {C : ℕ} {p : Program C} {fuel paid : ℕ} (ready : ReadyMachine p)
    {events : List Event} {result : Execution C} (ran : loop p fuel ready.1 events paid=some result) :
    totalLoop p ready events paid=some result := by
  induction fuel generalizing ready events paid result with
  | zero =>
    rw [totalLoop]
    split
    · rename_i missing
      simp only [loop,missing,Option.bind_none,reduceCtorEq] at ran
    · rename_i step inspected
      by_cases advanced : step.advanced=true
      · simp only [loop,inspected,Option.bind_some,advanced,ite_true,reduceCtorEq] at ran
      · rw [dite_eq_right advanced]
        simpa only [loop,inspected,Option.bind_some,ite_eq_right advanced] using ran
  | succ fuel ih =>
    rw [totalLoop]
    split
    · rename_i missing
      simp only [loop,missing,Option.bind_none,reduceCtorEq] at ran
    · rename_i step inspected
      by_cases advanced : step.advanced=true
      · rw [dite_eq_left advanced]
        simp only [loop,inspected,Option.bind_some,advanced,ite_true] at ran
        exact ih _ ran
      · rw [dite_eq_right advanced]
        simpa only [loop,inspected,Option.bind_some,ite_eq_right advanced] using ran

theorem total_matches {C : ℕ} {p : Program C} {fuel : ℕ} (ready : ReadyMachine p) {result : Execution C}
    (ran : execute p fuel ready.1=some result) : executeTotal p ready=some result :=
  totalLoop_matches ready ran

set_option maxHeartbeats 850000 in
private theorem loop_spec {C t paid : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t≤fuel)
    (previous : List Event) (spent : ℕ) :
    ∃ result fresh, loop p fuel m previous spent=some result ∧ Represents result.state out ∧
      result.events=previous.reverse++events ∧ result.state.physical.heap=m.physical.heap++fresh ∧
      spent≤result.operations := by
  induction trace generalizing m fuel previous spent with
  | done s =>
    obtain ⟨first,fresh,ran,agrees,heap⟩ := tick_spec p m s related
    rw [stopped] at agrees
    obtain ⟨closed,_,keep⟩ := agrees
    refine ⟨⟨first.state,previous.reverse,spent+first.operations+8⟩,fresh,?_,keep,
      (List.append_nil _).symm,heap,?_⟩
    · cases fuel <;> simp only [loop,ran,Option.bind_some,closed,Bool.false_eq_true,ite_false]
    · change spent ≤ spent+first.operations+8
      omega
  | @step s out first t paid events ran tail ih =>
    obtain ⟨step,localHeap,took,agrees,physical⟩ := tick_spec p m s related
    rw [ran] at agrees
    obtain ⟨active,effects,keep⟩ := agrees
    cases fuel with
    | zero => omega
    | succ fuel =>
      let cost := spent+step.operations+4*step.events.length+8
      obtain ⟨last,fresh,after,represented,rest,heap,charged⟩ :=
        ih stopped step.state keep fuel (by omega) (step.events.reverse++previous) cost
      refine ⟨last,localHeap++fresh,?_,represented,?_,?_,?_⟩
      · simp only [loop,took,Option.bind_some,active,ite_true,← show cost=spent+step.operations+4*step.events.length+8 from rfl,
          after]
      · rw [rest,List.reverse_append,List.reverse_reverse,effects,List.append_assoc]
      · rw [heap,physical,List.append_assoc]
      · exact (by unfold cost; omega : spent≤cost).trans charged

theorem execute_spec {C t paid : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t≤fuel) :
    ∃ result fresh, execute p fuel m=some result ∧ Represents result.state out ∧
      result.events=events ∧ result.state.physical.heap=m.physical.heap++fresh := by
  obtain ⟨result,fresh,ran,rep,seen,heap,_⟩ := loop_spec trace stopped m related fuel enough [] 0
  exact ⟨result,fresh,ran,rep,seen,heap⟩

open AddressedCompactController (ExtentWidth stepCells stepWork tick_metered stepCells_mono stepWork_mono)

theorem start_extent {C : ℕ} (pc : Fin C) (tape : Bits) : ExtentWidth (start pc tape).1 0 := by
  have root := PreparedPayloadTrie.trie_spec emptyTrie.tree PackedWordPairTable.empty_bound
  have extent := PackedWordPairTable.word_spec emptyTrie.next root.bound
  exact ⟨emptyTrie.next,extent.representation,le_rfl⟩

theorem start_records {C : ℕ} (pc : Fin C) (tape : Bits) :
    (start pc tape).1.physical.records=(start (0 : Fin 1) []).1.physical.records := rfl

theorem start_cost {C : ℕ} (pc : Fin C) (tape : Bits) :
    (start pc tape).2=(start (0 : Fin 1) []).2 := rfl

private theorem one_event {C : ℕ} {p : Program C} {s : BitState C} {r : Result Bits C}
    (ran : ImmutableReferenceSimulation.tick p s=some r) : r.events.length ≤ 1 := by
  have run : Run p 1 (r.cost+0) s (r.events++[]) r.state := .step ran (.done _)
  simpa only [List.append_nil] using AddressedGuardedRun.trace_events_le run

set_option maxHeartbeats 1400000 in
private theorem loop_metered {C t paid : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t ≤ fuel)
    (previous : List Event) (spent : ℕ) (result : Execution C) (ran : loop p fuel m previous spent=some result)
    {H B E A Hcap Bcap Ecap Pcap : ℕ}
    (logical : s.Bounded H B) (extent : ExtentWidth m E) (base : m.base.length ≤ A)
    (stepsH : H+t ≤ Hcap) (stepsB : B+t ≤ Bcap) (stepsE : E+3*(t+1) ≤ Ecap)
    (space : m.physical.records+(t+1)*stepCells A Ecap Hcap Bcap ≤ Pcap) :
    result.state.base=m.base ∧ ExtentWidth result.state (E+3*(t+1)) ∧
    result.state.physical.records ≤ m.physical.records+(t+1)*stepCells A Ecap Hcap Bcap ∧
    result.operations ≤ spent+(t+1)*(stepWork C Pcap A Ecap Hcap Bcap+12) := by
  induction trace generalizing m fuel previous spent result H B E with
  | done s =>
    have heap : m.physical.records ≤ Pcap := by omega
    obtain ⟨first,_,seen,agrees,_⟩ := tick_spec p m s related
    obtain ⟨step,checked,fixed,width,footprint,paid⟩ := tick_metered p m s related logical extent base heap
    have same := Option.some.inj (seen.symm.trans checked)
    subst step
    rw [stopped] at agrees
    obtain ⟨closed,_,_⟩ := agrees
    have done : some (⟨first.state,previous.reverse,spent+first.operations+8⟩ : Execution C)=some result := by
      cases fuel <;> simpa only [loop,seen,Option.bind_some,closed,Bool.false_eq_true,ite_false] using ran
    obtain rfl := Option.some.inj done
    have h : H ≤ Hcap := by omega
    have b : B ≤ Bcap := by omega
    have e : E ≤ Ecap := by omega
    have reached := footprint.trans (Nat.add_le_add_left (stepCells_mono le_rfl e h b) _)
    have work := paid.trans (stepWork_mono le_rfl le_rfl e h b)
    refine ⟨fixed,by simpa only [Nat.zero_add,Nat.mul_one] using width,?_,?_⟩
    · simpa only [Nat.zero_add,Nat.one_mul] using reached
    · change spent+first.operations+8 ≤ spent+(0+1)*(stepWork C Pcap A Ecap Hcap Bcap+12)
      omega
  | @step s out first t paid events taken tail ih =>
    have h : H ≤ Hcap := by omega
    have b : B ≤ Bcap := by omega
    have e : E ≤ Ecap := by omega
    have heap : m.physical.records ≤ Pcap := by omega
    obtain ⟨step,_,seen,agrees,_⟩ := tick_spec p m s related
    obtain ⟨measured,checked,fixed,width,footprint,paid⟩ := tick_metered p m s related logical extent base heap
    have same := Option.some.inj (seen.symm.trans checked)
    subst measured
    rw [taken] at agrees
    obtain ⟨active,effects,keep⟩ := agrees
    have equivalent := (tick_controlled logical taken).1
    have levelH : H+1+t ≤ Hcap := by omega
    have levelB : B+1+t ≤ Bcap := by omega
    have levelE : E+3+3*(t+1) ≤ Ecap := by omega
    let growth := stepCells A Ecap Hcap Bcap
    have recordBound : step.state.physical.records ≤ m.physical.records+growth :=
      footprint.trans (Nat.add_le_add_left (stepCells_mono le_rfl e h b) _)
    have remaining : step.state.physical.records+(t+1)*growth ≤ Pcap := by
      change m.physical.records+(t+1+1)*growth ≤ Pcap at space
      rw [Nat.add_mul,Nat.one_mul] at space
      omega
    have fee := paid.trans (stepWork_mono le_rfl le_rfl e h b)
    have eventCap : step.events.length ≤ 1 := by rw [effects]; exact one_event taken
    cases fuel with
    | zero => omega
    | succ left =>
      simp only [loop,seen,Option.bind_some,active,ite_true] at ran
      have budget := ih stopped step.state keep left (by omega) _ _ result ran equivalent width
        (by rw [fixed]; exact base) levelH levelB levelE remaining
      obtain ⟨lastBase,lastWidth,lastSpace,lastWork⟩ := budget
      refine ⟨lastBase.trans fixed,lastWidth.mono (by omega),?_,?_⟩
      · change result.state.physical.records ≤ m.physical.records+(t+1+1)*growth
        change result.state.physical.records ≤ step.state.physical.records+(t+1)*growth at lastSpace
        rw [Nat.add_mul,Nat.one_mul]
        omega
      · let budget := stepWork C Pcap A Ecap Hcap Bcap+12
        change result.operations ≤ spent+(t+1+1)*budget
        rw [Nat.add_mul,Nat.one_mul]
        change result.operations ≤ spent+step.operations+4*step.events.length+8+(t+1)*budget at lastWork
        omega

theorem execute_metered {C t paid H B E A : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t ≤ fuel) (logical : s.Bounded H B)
    (extent : ExtentWidth m E) (base : m.base.length ≤ A) :
    let records := m.physical.records+(t+1)*stepCells A (E+3*(t+1)) (H+t) (B+t)
    ∃ result fresh, execute p fuel m=some result ∧ Represents result.state out ∧
      result.events=events ∧ result.state.physical.heap=m.physical.heap++fresh ∧
      result.state.base=m.base ∧ ExtentWidth result.state (E+3*(t+1)) ∧ result.state.physical.records ≤ records ∧
      result.operations ≤ (t+1)*(stepWork C records A (E+3*(t+1)) (H+t) (B+t)+12) := by
  let records := m.physical.records+(t+1)*stepCells A (E+3*(t+1)) (H+t) (B+t)
  obtain ⟨result,fresh,ran,represented,ordered,heapPrefix⟩ := execute_spec trace stopped m related fuel enough
  obtain ⟨baseEq,preserved,space,work⟩ := loop_metered trace stopped m related fuel enough [] 0 result ran
    logical extent base (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Pcap:=records) (Nat.le_refl _)
  exact ⟨result,fresh,ran,represented,ordered,heapPrefix,baseEq,preserved,space,by simpa only [Nat.zero_add] using work⟩

end DirectedFlowCutGap.AddressedCompactExecution
