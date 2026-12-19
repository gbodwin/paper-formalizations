import DirectedFlowCutGap.PairedFrameCodec
import DirectedFlowCutGap.AddressedPackedStateImport
import DirectedFlowCutGap.AddressedSourcePolynomial
import DirectedFlowCutGap.EmittedFamilyGuard

/-! Execute the frame table on the addressed cache, including physical
startup and guarded event readback. No data structure is pre-installed. -/
namespace DirectedFlowCutGap.PairedFrameAddressed
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedPackedStateImport (load load_spec loadedRecords loadedExtent importBudget)
open AddressedCachedRunBudget (paidLimit execute_paid)
open AddressedCachedController (execute Machine Execution)
open PairedFrameStream (program initial bounded gas terminal enough)
open PairedFrameMachine (frame)
open PairedFrameCodec (limit inputBits vertex_bound edge_bound)
open MeasuredPairedOutputCodec (vertexFields edgeFields)
open FamilyInputProgram (encode)
open EmittedFamilyGuard (collect)
open Polynomial

def resume (n : ℕ) (source : Bits) (packed : Option (Machine 57 × ℕ)) : Option Bits × ℕ :=
  match packed with
  | none => (none,8)
  | some m =>
    match execute program (gas (limit n)) m.1 with
    | none => (none,m.2+8)
    | some run =>
      let out := collect run.state.physical.source run.events source
      ((if run.state.pc = 44 then out.1 else none),m.2+run.operations+out.2+12)

def dispatch (n : ℕ) (source : Bits) := resume n source (load (initial source))

theorem evaluated {n : ℕ} {m : Machine 57 × ℕ} {last : Execution 57}
    {packed : Option (Machine 57 × ℕ)} (src : Bits) (loaded : packed = some m)
    (ran : execute program (gas (limit n)) m.1 = some last) (stopped : last.state.pc = 44) :
    resume n src packed =
      ((collect last.state.physical.source last.events src).1,
        m.2+last.operations+(collect last.state.physical.source last.events src).2+12) := by
  simp only [resume,loaded,ran,stopped,ite_true]

def budget (n : ℕ) : ℕ :=
  let t := gas (limit n)
  importBudget 0 0 + paidLimit 57 1 0 (loadedRecords 0 0) (loadedExtent 0) t + 8*(t+1)+12

attribute [local irreducible] program load loadedRecords loadedExtent importBudget paidLimit execute collect in
set_option maxHeartbeats 650000 in
set_option maxRecDepth 2048 in
theorem dispatch_spec {n : ℕ} (dim tag : Bits) (xs : List Bits) (tape : Bits)
    (cap : (encode (dim::tag::xs)).length ≤ limit n) :
    let actual := dispatch n (encode (dim::tag::xs)++tape)
    actual.1 = some (frame dim tag xs ++ tape) ∧ actual.2 ≤ budget n := by
  let words := encode (dim::tag::xs)
  let src := words++tape
  obtain ⟨m,loaded,rep,extent,space,prep⟩ := load_spec (initial src) (bounded src) rfl
  rw [show (initial src).heap.length = 0 from rfl] at extent space prep
  obtain ⟨q,out,r,halt,pc,suffix,_⟩ := terminal dim tag xs tape
  rw [ImmutableReferenceTerminal.attempt_result] at halt
  have fits := (enough dim tag xs).trans
    (show gas words.length ≤ gas (limit n) from Nat.add_le_add_right (Nat.mul_le_mul_left 14 cap) 9)
  obtain ⟨last,_,ran,after,effects,_,_,_,fee⟩ :=
    execute_paid r halt (bounded src) m.1 rep extent _ fits
  have paid : last.operations ≤ paidLimit 57 1 0 (loadedRecords 0 0) (loadedExtent 0) (gas (limit n)) :=
    fee.trans (AddressedCachedRunBudget.paidLimit_mono le_rfl le_rfl space le_rfl fits)
  obtain ⟨answer,cost⟩ := EmittedFamilyGuard.requests tape (frame dim tag xs) words src
  have withinFee := cost.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
    ((AddressedGuardedRun.trace_events_le r).trans fits) 1))
  change (dispatch n src).1 = _ ∧ (dispatch n src).2 ≤ budget n
  rw [dispatch,evaluated src loaded ran (after.pc.trans pc),after.tape,suffix,effects]
  dsimp only
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) withinFee) 12⟩
  exact answer.trans (ite_eq_left (by simp [src]))

theorem polynomial : ∃ p : Polynomial ℕ, ∀ n, p.eval n = budget n := by
  let fuel : Polynomial ℕ := gas (limit X)
  obtain ⟨p,eq⟩ := AddressedSourcePolynomial.initialized_run_polynomial 57 (loadedRecords 0 0) fuel
  refine ⟨C (importBudget 0 0) + p + 8*(fuel+1)+12,fun n => ?_⟩
  have fe : fuel.eval n = gas (limit n) := by
    simp only [fuel,gas,limit,eval_add,eval_mul,eval_ofNat,eval_X]
  simp only [eval_add,eval_C,eval_mul,eval_one,eval_ofNat,eq,fe,budget]
  rfl

theorem both : ∃ p : Polynomial ℕ, ∀ n (tape : Bits),
    (∀ out : EncodedVertexSolver.Output n,
      let actual := dispatch n (inputBits n (vertexFields out) ++ tape)
      actual.1 = some (MeasuredPairedOutputCodec.vertex ⟨n,out,tape⟩).1 ∧ actual.2 ≤ p.eval n) ∧
    (∀ out : EncodedEdgeSolver.Output n,
      let actual := dispatch n (inputBits n (edgeFields out) ++ tape)
      actual.1 = some (MeasuredPairedOutputCodec.edge ⟨n,out,tape⟩).1 ∧ actual.2 ≤ p.eval n) := by
  obtain ⟨p,eq⟩ := polynomial
  refine ⟨p,fun n tape => ⟨?_,?_⟩⟩
  · intro out
    dsimp only
    rw [MeasuredPairedOutputCodec.vertex_fields,eq]
    exact dispatch_spec _ _ _ tape (vertex_bound out)
  · intro out
    dsimp only
    rw [MeasuredPairedOutputCodec.edge_fields,eq]
    exact dispatch_spec _ _ _ tape (edge_bound out)

end DirectedFlowCutGap.PairedFrameAddressed
