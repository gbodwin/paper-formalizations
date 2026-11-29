import DirectedFlowCutGap.AddressedCachedBootstrap
import DirectedFlowCutGap.RawSourceFraming
import DirectedFlowCutGap.ReferenceSourcePadding
import DirectedFlowCutGap.SourceFrameCompletion

/-! Run the original raw source framing table from the executable empty cache,
charging the literal input-length pass and exact request-count validation. -/
namespace DirectedFlowCutGap.AddressedRawSourceFraming

open BinaryArithmetic ImmutableReferenceSimulation ReferenceSourcePadding
open AddressedCachedBootstrap (start emptyState empty_bounded start_spec)
open AddressedCachedController (Machine Represents execute execute_refines)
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

private theorem observed (source : Bits) (got : AddressedCachedController.Execution 64)
    (executed : drive (start (48 : Fin 64) source).1 source.length = some got) :
    (read source).1 = if requests got.events ≤ source.length then some got.state else none :=
  congrArg (fun result => (project source.length (start (48 : Fin 64) source).2 result).1) executed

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
      logical.pc = 51 ∧ logical.stack = [] ∧ value logical.next = logical.heap.length := by
  obtain ⟨paid,out,ran,c,m,d,pc,tape,frames,dense,_,_⟩ := read_framed costs matrix demands suffix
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
  have represented := start_spec (48 : Fin 64) source
  have ready := empty_bounded (48 : Fin 64) source
  have rawRun : Run program (framingSteps costs matrix demands) paid (emptyState 48 source)
      ((encode costs matrix demands).map Event.request) logical := adjusted
  obtain ⟨actual,_,executed,retained,effects,_⟩ :=
    execute_refines rawRun stop ready _ represented (8*(source.length+6)) cap
  exact ⟨actual,logical,(drive.eq_def _ _).trans executed,retained,effects,rfl,c,m,d,pc,frames,dense⟩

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
theorem read_correct {source : Bits} {costs matrix demands : List (Bits × Bits)} {suffix : Bits}
    (wire : source = encode costs matrix demands++suffix) :
    ∃ actual logical, (read source).1 = some actual ∧ Represents actual logical ∧
      actual.physical.source = suffix ∧
      Table (eraseState logical).heap (eraseState logical).registers.a costs ∧
      Table (eraseState logical).heap (eraseState logical).registers.b matrix ∧
      Table (eraseState logical).heap (eraseState logical).registers.d demands ∧
      logical.pc = 51 ∧ logical.stack = [] ∧ value logical.next = logical.heap.length := by
  have framed : source++List.replicate 0 false = encode costs matrix demands++suffix := by
    simpa only [List.replicate_zero,List.append_nil] using wire
  obtain ⟨got,logical,executed,retained,events,tape,c,m,d,pc,stack,dense⟩ :=
    lifted source 0 (by decide) costs matrix demands suffix framed
  have fits : (encode costs matrix demands).length ≤ source.length := by
    rw [wire,List.length_append]
    omega
  refine ⟨got.state,logical,?_,retained,?_,c,m,d,pc,stack,dense⟩
  · have within : requests got.events ≤ source.length := by
      simpa only [events,requests_literal] using fits
    exact (observed source got executed).trans (ite_eq_left within)
  · rw [retained.tape,tape,wire,List.drop_left]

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
    obtain ⟨got,_,executed,_,events,_,_,_,_,_,_,_⟩ :=
      lifted source padding small costs matrix demands suffix framed
    have large : ¬ (encode costs matrix demands).length ≤ source.length := by
      intro fits
      exact invalid ⟨costs,matrix,demands,source.drop (encode costs matrix demands).length,exact_prefix padding framed fits⟩
    have denied : ¬ requests got.events ≤ source.length := by
      simpa only [events,requests_literal] using large
    exact (observed source got executed).trans (ite_eq_right denied)

end DirectedFlowCutGap.AddressedRawSourceFraming
