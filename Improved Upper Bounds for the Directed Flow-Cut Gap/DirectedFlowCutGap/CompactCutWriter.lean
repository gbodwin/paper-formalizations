import DirectedFlowCutGap.PairedFrameEmpty
import DirectedFlowCutGap.AddressedCompactResourcePolynomial

/-! Run the paired output table on the compact addressed heap. Initialization,
instruction work, stopped attempt and event collection are charged. -/
namespace DirectedFlowCutGap.CompactCutWriter
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Execution)
open AddressedCompactExecution (start start_spec start_extent start_cost start_records execute
  execute_metered execute_spec)
open AddressedCompactResourcePolynomial (runLimit runLimit_nat runLimit_mono runLimit_eval recordLimit_nat)
open PairedFrameStream (program initial bounded gas terminal enough ticks)
open PairedFrameCodec (limit)
open PairedFrameMachine (frame)
open FamilyInputProgram (encode)
open EmittedFamilyGuard (collect)
open Polynomial

def readback (source : Bits) (startup : ℕ) : Option (Execution 57) → Option Bits × ℕ
  | none => (none,startup+8)
  | some run =>
    let out := collect run.state.physical.source run.events source
    ((if run.state.pc = 44 then out.1 else none),startup+run.operations+out.2+12)

def dispatch (n : ℕ) (source : Bits) : Option Bits × ℕ :=
  let init := start (30 : Fin 57) source
  readback source init.2 (execute program (gas (limit n)) init.1)

def records : ℕ := (start (0 : Fin 1) []).1.physical.records
def setup : ℕ := (start (0 : Fin 1) []).2

def budget (n : ℕ) : ℕ :=
  let t := gas (limit n)
  setup + runLimit 57 records 0 0 1 0 t + 8*(t+1) + 12

attribute [local irreducible] start execute program in
theorem empty_rejected (n : ℕ) (tape : Bits) : (dispatch n (false::tape)).1 = none := by
  obtain ⟨q,out,r,halt,pc,_⟩ := PairedFrameEmpty.stops tape
  have fits : 8 ≤ gas (limit n) := by unfold gas; omega
  let src := false::tape
  let m := (start (30 : Fin 57) src).1
  have rel : AddressedCompactController.Represents m (initial src) := start_spec (30 : Fin 57) src
  obtain ⟨last,_,ran,after,_⟩ := execute_spec r halt m rel _ fits
  have bad : last.state.pc ≠ 44 := by rw [after.pc,pc]; decide
  change (readback src (start (30 : Fin 57) src).2 (execute program (gas (limit n)) m)).1 = none
  rw [ran,readback,ite_eq_right bad]

attribute [local irreducible] start execute program runLimit in
private theorem metered {src : Bits} {steps q fuel : ℕ} {events : List Event}
    {out : BitState 57}
    (r : Run program steps q (initial src) events out)
    (halt : tick program out = none) (fits : steps ≤ fuel) :
    ∃ last, execute program fuel (start (30 : Fin 57) src).1 = some last ∧
      last.state.pc = out.pc ∧ last.state.physical.source = out.source ∧
      last.events = events ∧ last.operations ≤ runLimit 57 records 0 0 1 0 fuel := by
  let m := (start (30 : Fin 57) src).1
  have rel : AddressedCompactController.Represents m (initial src) := start_spec (30 : Fin 57) src
  have base : m.base.length ≤ 0 := by unfold m; rw [start]; exact le_rfl
  obtain ⟨last,_,ran,after,effects,_,_,_,_,fee⟩ :=
    execute_metered r halt m rel fuel fits (bounded src) (start_extent (30 : Fin 57) src) base
  have stored : m.physical.records = records := start_records (30 : Fin 57) src
  rw [stored] at fee
  have spent : last.operations ≤ runLimit 57 records 0 0 1 0 steps := by
    rw [runLimit_nat,recordLimit_nat]
    simpa only [Nat.zero_add] using fee
  exact ⟨last,ran,after.pc,after.tape,effects,spent.trans (runLimit_mono _ _ _ _ _ _ fits)⟩

attribute [local irreducible] collect in
private theorem project {src word bits tape : Bits} {last : Execution 57} {init maxFee fuel : ℕ}
    (pc : last.state.pc = 44) (suffix : last.state.physical.source = tape)
    (effects : last.events = bits.map Event.request ++ word.map Event.emit)
    (fit : bits.length ≤ src.length) (paid : last.operations ≤ maxFee)
    (len : last.events.length ≤ fuel) :
    (readback src init (some last)).1 = some (word ++ tape) ∧
    (readback src init (some last)).2 ≤ init + maxFee + 8*(fuel+1) + 12 := by
  obtain ⟨answer,cost⟩ := EmittedFamilyGuard.requests tape word bits src
  rw [effects] at len
  have withinFee := cost.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right len 1))
  simp only [readback,pc,ite_true,suffix,effects,answer,ite_eq_left fit,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left paid init) withinFee) 12

private theorem transport {a b cap : ℕ} {src result : Bits}
    {run : Option (Execution 57)} {last : Execution 57}
    (h : run = some last) (eq : a = b)
    (obs : (readback src b (some last)).1 = some result ∧
      (readback src b (some last)).2 ≤ cap) :
    (readback src a run).1 = some result ∧ (readback src a run).2 ≤ cap := by
  rw [h,eq]
  exact obs

attribute [local irreducible] start execute program collect runLimit readback in
theorem dispatch_spec {n : ℕ} (dim tag : Bits) (xs : List Bits) (tape : Bits)
    (cap : (encode (dim::tag::xs)).length ≤ limit n) :
    let actual := dispatch n (encode (dim::tag::xs)++tape)
    actual.1 = some (frame dim tag xs ++ tape) ∧ actual.2 ≤ budget n := by
  let words := encode (dim::tag::xs)
  let src := words++tape
  obtain ⟨q,out,r,halt,pc,suffix,_⟩ := terminal dim tag xs tape
  rw [ImmutableReferenceTerminal.attempt_result] at halt
  have fits := (enough dim tag xs).trans
    (show gas words.length ≤ gas (limit n) from Nat.add_le_add_right (Nat.mul_le_mul_left 14 cap) 9)

  obtain ⟨last,ran,after,unread,effects,price⟩ := metered r halt fits
  have len := (AddressedGuardedRun.trace_events_le r).trans fits

  have enoughInput : words.length ≤ src.length := by
    unfold src
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have len' : last.events.length ≤ gas (limit n) := by rw [effects]; exact len
  have obs := project (init:=setup) (src:=src) (bits:=words) (word:=frame dim tag xs)
    (after.trans pc) (unread.trans suffix) effects enoughInput price len'
  have same : (start (30 : Fin 57) src).2 = setup := start_cost (30 : Fin 57) src
  exact transport (cap:=budget n) ran same obs

theorem polynomial : ∃ p : Polynomial ℕ, ∀ n, p.eval n = budget n := by
  let fuel : Polynomial ℕ := gas (limit X)
  refine ⟨C setup + runLimit 57 (C records) 0 0 1 0 fuel + 8*(fuel+1) + 12,fun n => ?_⟩
  simp only [budget,runLimit_eval,fuel,gas,limit,eval_add,eval_mul,eval_ofNat,eval_X,eval_C,
    eval_one,eval_zero]

end DirectedFlowCutGap.CompactCutWriter
