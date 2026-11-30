import DirectedFlowCutGap.AddressedCompactResourcePolynomial
import DirectedFlowCutGap.RawSourceFraming
import DirectedFlowCutGap.ReferenceSourcePadding
import DirectedFlowCutGap.SourceFrameCompletion

/-! Run the original raw source framing table from the compact empty cache,
charging the literal input-length pass and exact request-count validation. -/
namespace DirectedFlowCutGap.AddressedCompactRawSourceFraming

open BinaryArithmetic ImmutableReferenceSimulation ReferenceSourcePadding
open AddressedCachedBootstrap (emptyState empty_bounded)
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open AddressedCompactExecution (start start_spec start_extent start_cost start_records execute execute_metered)
open AddressedCompactResourcePolynomial (recordLimit recordLimit_nat runLimit runLimit_nat recordLimit_mono runLimit_mono)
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

def framingFuel {R : Type*} [Semiring R] (sourceLength : R) : R := 8*(sourceLength+6)
def initialRecords : ℕ := (start (0 : Fin 1) []).1.physical.records

def recordBound (sourceLength : ℕ) : ℕ := recordLimit initialRecords 0 0 1 0 (framingFuel sourceLength)

def workBound (sourceLength : ℕ) : ℕ :=
  (start (0 : Fin 1) []).2+runLimit 64 initialRecords 0 0 1 0 (framingFuel sourceLength)+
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
      actual.state.physical.records ≤ recordBound source.length ∧ actual.state.base.length ≤ 0 ∧
      actual.operations ≤ runLimit 64 initialRecords 0 0 1 0 (framingFuel source.length) := by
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
  have ready := empty_bounded (48 : Fin 64) source
  have rawRun : Run program (framingSteps costs matrix demands) paid (emptyState 48 source)
      ((encode costs matrix demands).map Event.request) logical := adjusted
  let initial := (start (48 : Fin 64) source).1
  have zeroBase : initial.base.length ≤ 0 := le_rfl
  obtain ⟨actual,_,executed,retained,effects,_,sameBase,_,physical,charge⟩ :=
    execute_metered rawRun stop initial (start_spec _ _) (8*(source.length+6)) cap ready (start_extent _ _) zeroBase
  change framingSteps costs matrix demands ≤ framingFuel source.length at cap
  have bound : logical.Bounded (1+framingSteps costs matrix demands) (framingSteps costs matrix demands) := outBound
  have stored : initial.physical.records=initialRecords := start_records (48 : Fin 64) source
  rw [stored] at physical charge
  let usedSteps := framingSteps costs matrix demands
  have footprint : actual.state.physical.records ≤ recordLimit initialRecords 0 0 1 0 usedSteps := by
    rw [recordLimit_nat]
    simpa only [usedSteps,Nat.zero_add] using physical
  have spent : actual.operations ≤ runLimit 64 initialRecords 0 0 1 0 usedSteps := by
    rw [runLimit_nat,recordLimit_nat]
    simpa only [usedSteps,Nat.zero_add] using charge
  exact ⟨actual,logical,(drive.eq_def _ _).trans executed,retained,effects,rfl,c,m,d,pc,frames,dense,
    bound.mono (Nat.add_le_add_left cap 1) cap,footprint.trans (recordLimit_mono _ _ _ _ _ cap),
    sameBase ▸ zeroBase,spent.trans (runLimit_mono _ _ _ _ _ _ cap)⟩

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
      actual.physical.records ≤ recordBound source.length ∧ actual.base.length ≤ 0 := by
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

open Polynomial in
theorem recordBound_eval (x : ℕ) :
    (recordLimit (C initialRecords) 0 0 1 0 (framingFuel X)).eval x=recordBound x := by
  simp only [recordBound,AddressedCompactResourcePolynomial.recordLimit_eval,framingFuel,
    eval_C,eval_zero,eval_one,eval_mul,eval_add,eval_ofNat,eval_X]

open Polynomial in
theorem work_polynomial : ∃ p : Polynomial ℕ, ∀ source : Bits, (read source).2 ≤ p.eval source.length := by
  refine ⟨C (start (0 : Fin 1) []).2+runLimit 64 (C initialRecords) 0 0 1 0 (framingFuel X)+
    8*(X+6)+4*X+16,fun source => ?_⟩
  simp only [eval_add,AddressedCompactResourcePolynomial.runLimit_eval,framingFuel,
    eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,eval_X]
  exact read_paid source

end DirectedFlowCutGap.AddressedCompactRawSourceFraming
