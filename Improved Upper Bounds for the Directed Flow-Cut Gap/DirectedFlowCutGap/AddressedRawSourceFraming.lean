import DirectedFlowCutGap.AddressedCachedBootstrap
import DirectedFlowCutGap.AddressedCachedRunBudget
import DirectedFlowCutGap.RawSourceFraming
import DirectedFlowCutGap.ReferenceSourcePadding
import DirectedFlowCutGap.SourceFrameCompletion

/-! Run the original raw source framing table from the executable empty cache,
charging the literal input-length pass and exact request-count validation. -/
namespace DirectedFlowCutGap.AddressedRawSourceFraming

open BinaryArithmetic ImmutableReferenceSimulation ReferenceSourcePadding
open AddressedCachedBootstrap (start emptyState empty_bounded start_with_extent start_cost start_records)
open AddressedCachedController (Machine Represents ExtentWithin execute)
open AddressedCachedRunBudget (execute_paid extentLimit physicalLimit paidLimit)
open PackingSourceInput (encode)
open RawSourceFraming (program framingSteps instructions_bound read_framed)
open WordPairTableRead (Table)

@[irreducible] private def drive (machine : Machine 64) (length : ℕ) :
    Option (AddressedCachedController.Execution 64) :=
  execute program (8*(length+6)) machine

private def project (length startup : ℕ) :
    Option (AddressedCachedController.Execution 64) → Option (Machine 64) × ℕ
  | none => (none,startup+4*length+12)
  | some got =>
    (if requests got.events ≤ length then some got.state else none,
      startup+got.operations+8*got.events.length+4*length+16)

def read (source : Bits) : Option (Machine 64) × ℕ :=
  let length := source.length
  let initial := start (48 : Fin 64) source
  project length initial.2 (drive initial.1 length)

def framingFuel (sourceLength : ℕ) : ℕ := 8*(sourceLength+6)
def initialRecords : ℕ := (start (0 : Fin 1) []).1.physical.records

def recordBound (sourceLength : ℕ) : ℕ :=
  physicalLimit 1 0 initialRecords 8 (framingFuel sourceLength)

def extentBound (sourceLength : ℕ) : ℕ :=
  let fuel := framingFuel sourceLength
  extentLimit 1 8 fuel+3*(1+fuel)+11

def workBound (sourceLength : ℕ) : ℕ :=
  (start (0 : Fin 1) []).2+paidLimit 64 1 0 initialRecords 8 (framingFuel sourceLength)+
    8*(sourceLength+6)+4*sourceLength+16

private theorem observed (source : Bits) (got : AddressedCachedController.Execution 64)
    (executed : drive (start (48 : Fin 64) source).1 source.length = some got) :
    (read source).1 = if requests got.events ≤ source.length then some got.state else none :=
  congrArg (fun result => (project source.length (start (48 : Fin 64) source).2 result).1) executed

set_option maxHeartbeats 850000 in
private theorem lifted (source : Bits) (padding : ℕ) (small : padding ≤ 6)
    (costs matrix demands : List (Bits × Bits)) (suffix : Bits)
    (framed : source++List.replicate padding false = encode costs matrix demands++suffix) :
    let used := encode costs matrix demands
    ∃ actual logical,
      drive (start (48 : Fin 64) source).1 source.length = some actual ∧
      Represents actual.state logical ∧ actual.events = used.map Event.request ∧
      logical.source = source.drop used.length ∧
      Table (eraseState logical).heap (eraseState logical).registers.a costs ∧
      Table (eraseState logical).heap (eraseState logical).registers.b matrix ∧
      Table (eraseState logical).heap (eraseState logical).registers.d demands ∧
      logical.pc = 51 ∧ logical.stack = [] ∧ value logical.next = logical.heap.length ∧
      logical.Bounded (1+framingFuel source.length) (framingFuel source.length) ∧
      actual.state.physical.records ≤ recordBound source.length ∧ ExtentWithin actual.state (extentBound source.length) ∧
      actual.operations ≤ paidLimit 64 1 0 initialRecords 8 (framingFuel source.length) := by
  obtain ⟨paid,out,ran,c,m,d,pc,tape,frames,dense,outBound,_⟩ := read_framed costs matrix demands suffix
  have sourceEq : (PackingSourceInput.initial (encode costs matrix demands++suffix)).source =
      source++List.replicate padding false := framed.symm
  have adjusted := trim ran source padding sourceEq
  simp only [requests_literal] at adjusted
  let logical := withSource out (source.drop (encode costs matrix demands).length)
  have stop : ImmutableReferenceSimulation.tick program logical = none := by
    simp [ImmutableReferenceSimulation.tick,logical,withSource,program,pc]
  have count := congrArg List.length framed
  simp only [List.length_append,List.length_replicate] at count
  have cap : framingSteps costs matrix demands ≤ 8*(source.length+6) := by
    have steps := instructions_bound costs matrix demands
    omega
  obtain ⟨represented,initialExtent⟩ := start_with_extent (48 : Fin 64) source
  have ready := empty_bounded (48 : Fin 64) source
  have rawRun : Run program (framingSteps costs matrix demands) paid (emptyState 48 source)
      ((encode costs matrix demands).map Event.request) logical := adjusted
  obtain ⟨actual,_,executed,retained,effects,_,physical,storedExtent,charge⟩ :=
    execute_paid rawRun stop ready _ represented initialExtent (8*(source.length+6)) cap
  change framingSteps costs matrix demands ≤ framingFuel source.length at cap
  rw [start_records] at physical charge
  have bound : logical.Bounded (1+framingSteps costs matrix demands) (framingSteps costs matrix demands) := outBound
  refine ⟨actual,logical,(drive.eq_def _ _).trans executed,retained,effects,rfl,c,m,d,pc,frames,dense,
    bound.mono (Nat.add_le_add_left cap 1) cap,?_,?_,?_⟩
  · exact physical.trans (by unfold recordBound initialRecords; gcongr)
  · apply storedExtent.mono
    have enough := AddressedCachedRunBudget.extentLimit_mono (H:=1) (E:=8) le_rfl le_rfl cap
    dsimp only [extentBound]
    omega
  · exact charge.trans (by unfold initialRecords; gcongr)

private theorem exact_prefix {source framed suffix : Bits} (padding : ℕ)
    (wire : source++List.replicate padding false = framed++suffix) (size : framed.length ≤ source.length) :
    source = framed++source.drop framed.length := by
  have taken := congrArg (List.take framed.length) wire
  rw [List.take_append_of_le_length size,List.take_left] at taken
  calc
    source = source.take framed.length++source.drop framed.length := (List.take_append_drop ..).symm
    _ = framed++source.drop framed.length := congrArg (· ++ source.drop framed.length) taken

/-- The addressed parser accepts the original three tables and keeps their
representation, caller registers and exact unread source for the next phase. -/
theorem read_checked {source : Bits} {costs matrix demands : List (Bits × Bits)} {suffix : Bits}
    (wire : source = encode costs matrix demands++suffix) :
    ∃ actual logical, (read source).1 = some actual ∧ Represents actual logical ∧
      actual.physical.source = suffix ∧
      Table (eraseState logical).heap (eraseState logical).registers.a costs ∧
      Table (eraseState logical).heap (eraseState logical).registers.b matrix ∧
      Table (eraseState logical).heap (eraseState logical).registers.d demands ∧
      logical.pc = 51 ∧ logical.stack = [] ∧ value logical.next = logical.heap.length ∧
      logical.Bounded (1+framingFuel source.length) (framingFuel source.length) ∧
      actual.physical.records ≤ recordBound source.length ∧ ExtentWithin actual (extentBound source.length) := by
  have framed : source++List.replicate 0 false = encode costs matrix demands++suffix := by
    simpa only [List.replicate_zero,List.append_nil] using wire
  obtain ⟨got,logical,executed,retained,events,tape,c,m,d,pc,stack,dense,bounded,space,extent,_⟩ :=
    lifted source 0 (by decide) costs matrix demands suffix framed
  have fits : (encode costs matrix demands).length ≤ source.length := by
    rw [wire,List.length_append]
    omega
  refine ⟨got.state,logical,?_,retained,?_,c,m,d,pc,stack,dense,bounded,space,extent⟩
  · have within : requests got.events ≤ source.length := by
      simpa only [events,requests_literal] using fits
    exact (observed source got executed).trans (ite_eq_left within)
  · rw [retained.tape,tape,wire,List.drop_left]

theorem read_correct {source : Bits} {costs matrix demands : List (Bits × Bits)} {suffix : Bits}
    (wire : source = encode costs matrix demands++suffix) :
    ∃ actual logical, (read source).1 = some actual ∧ Represents actual logical ∧
      actual.physical.source = suffix ∧
      Table (eraseState logical).heap (eraseState logical).registers.a costs ∧
      Table (eraseState logical).heap (eraseState logical).registers.b matrix ∧
      Table (eraseState logical).heap (eraseState logical).registers.d demands ∧
      logical.pc = 51 ∧ logical.stack = [] ∧ value logical.next = logical.heap.length := by
  obtain ⟨actual,logical,ran,stored,tape,c,m,d,pc,stack,dense,_⟩ := read_checked wire
  exact ⟨actual,logical,ran,stored,tape,c,m,d,pc,stack,dense⟩

theorem read_none (source : Bits) :
    (read source).1 = none ↔ ¬ ∃ costs matrix demands suffix, source = encode costs matrix demands++suffix := by
  constructor
  · intro rejected witness
    obtain ⟨costs,matrix,demands,suffix,valid⟩ := witness
    obtain ⟨actual,_,accepted,_⟩ := read_correct valid
    rw [accepted] at rejected
    cases rejected
  · intro invalid
    obtain ⟨padding,small,costs,matrix,demands,suffix,framed⟩ := SourceFrameCompletion.all source
    obtain ⟨got,_,executed,_,events,_,_,_,_,_,_,_,_⟩ :=
      lifted source padding small costs matrix demands suffix framed
    have large : ¬ (encode costs matrix demands).length ≤ source.length := by
      intro fits
      exact invalid ⟨costs,matrix,demands,source.drop (encode costs matrix demands).length,exact_prefix padding framed fits⟩
    have denied : ¬ requests got.events ≤ source.length := by
      simpa only [events,requests_literal] using large
    exact (observed source got executed).trans (ite_eq_right denied)

theorem read_paid (source : Bits) : (read source).2 ≤ workBound source.length := by
  obtain ⟨padding,small,costs,matrix,demands,suffix,framed⟩ := SourceFrameCompletion.all source
  obtain ⟨got,_,ran,_,events,_,_,_,_,_,_,_,_,_,_,paid⟩ :=
    lifted source padding small costs matrix demands suffix framed
  have size := congrArg List.length framed
  simp only [List.length_append,List.length_replicate] at size
  have used : got.events.length ≤ source.length+6 := by
    rw [events,List.length_map]
    omega
  have measured := congrArg (fun result => (project source.length (start (48 : Fin 64) source).2 result).2) ran
  change (read source).2 = (start (48 : Fin 64) source).2+got.operations+8*got.events.length+4*source.length+16
    at measured
  rw [measured,start_cost]
  unfold workBound
  omega

theorem read_limits {source : Bits} {frame : Machine 64} (actual : (read source).1 = some frame) :
    frame.physical.records ≤ recordBound source.length ∧ ExtentWithin frame (extentBound source.length) ∧
    ∃ logical, Represents frame logical ∧ logical.Bounded (1+framingFuel source.length) (framingFuel source.length) := by
  obtain ⟨padding,small,costs,matrix,demands,suffix,framed⟩ := SourceFrameCompletion.all source
  obtain ⟨got,logical,ran,kept,_,_,_,_,_,_,_,_,bounded,physical,extent,_⟩ :=
    lifted source padding small costs matrix demands suffix framed
  have result := (observed source got ran).symm.trans actual
  split at result
  · have eq := Option.some.inj result
    subst frame
    exact ⟨physical,extent,logical,kept,bounded⟩
  · cases result

end DirectedFlowCutGap.AddressedRawSourceFraming
