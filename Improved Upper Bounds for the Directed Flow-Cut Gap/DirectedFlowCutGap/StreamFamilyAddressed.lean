import DirectedFlowCutGap.StreamFamilyTrace

/-! Bootstrap the physical cache for an empty logical heap. No family,
count, address, or index is loaded by the host. -/
namespace DirectedFlowCutGap.StreamFamilyAddressed
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedPackedStateImport (load load_spec loadedRecords loadedExtent importBudget)
open AddressedCachedRunBudget (paidLimit execute_paid)
open AddressedCachedController (execute Machine Execution)
open StreamFamilyProgram (program initial bounded)
open StreamFamilyTrace (gas terminal)
open FamilyInputProgram (encode)
open EmittedFamilyGuard (collect)
open EmittedFamilyAddressed (join)
open FusedFamilyRejection (result)
open FusedFamilySemantics (expected)

def resume (N : ℕ) (source : Bits) (packed : Option (Machine 208 × ℕ)) : Option Bits × ℕ :=
  match packed with
  | none => (none,8)
  | some m =>
    match execute program (gas N) m.1 with
    | none => (none,m.2+8)
    | some run =>
      let out := collect run.state.physical.source run.events source
      (out.1,m.2+run.operations+out.2+8)

def dispatch (N : ℕ) (source : Bits) := resume N source (load (initial source))

theorem evaluated {N : ℕ} {m : Machine 208 × ℕ} {last : Execution 208}
    {packed : Option (Machine 208 × ℕ)} (src : Bits) (loaded : packed = some m)
    (ran : execute program (gas N) m.1 = some last) :
    resume N src packed =
      ((collect last.state.physical.source last.events src).1,
        m.2+last.operations+(collect last.state.physical.source last.events src).2+8) := by
  simp only [resume,loaded,ran]

def limit (N : ℕ) : ℕ :=
  importBudget 0 0+paidLimit 208 1 0 (loadedRecords 0 0) (loadedExtent 0) (gas N)+8*(gas N+1)+8

theorem gas_mono {n N : ℕ} (h : n ≤ N) : gas n ≤ gas N := by
  unfold gas EmittedFamilyMachine.gas FusedFamilyTrace.gas FusedFamilyTrace.limit
    PhysicalBoundedDrawProgram.instructionBound StoredFamilyTrace.budget
  gcongr

attribute [local irreducible] program load loadedRecords loadedExtent importBudget paidLimit execute collect gas in
set_option maxHeartbeats 650000 in
set_option maxRecDepth 2048 in
theorem dispatch_spec {xs : List Bits} {tape x : Bits} {N : ℕ}
    (within : xs[value (result xs.length tape).index]? = some x)
    (cap : (encode xs).length ≤ N) :
    let src := encode xs++tape
    (dispatch N src).1 = (expected xs tape).map join ∧ (dispatch N src).2 ≤ limit N := by
  let src := encode xs++tape
  let got := result xs.length tape
  obtain ⟨m,loaded,rep,extent,space,prep⟩ := load_spec (initial src) (bounded src) rfl
  rw [show (initial src).heap.length = 0 from rfl] at extent space prep
  obtain ⟨t,q,out,enough,r,halt,_,suffix⟩ := terminal within
  have fits := enough.trans (gas_mono cap)
  obtain ⟨last,_,ran,after,effects,_,_,_,fee⟩ :=
    execute_paid r halt (bounded src) m.1 rep extent _ fits
  have paid : last.operations ≤ paidLimit 208 1 0 (loadedRecords 0 0) (loadedExtent 0) (gas N) := by
    exact fee.trans (AddressedCachedRunBudget.paidLimit_mono le_rfl le_rfl space le_rfl fits)
  obtain ⟨answer,cost⟩ := EmittedFamilyGuard.requests got.suffix x (encode xs++got.requests) src
  have withinFee := cost.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
    ((AddressedGuardedRun.trace_events_le r).trans fits) 1))
  change (dispatch N src).1 = (expected xs tape).map join ∧ (dispatch N src).2 ≤ limit N
  rw [dispatch,evaluated src loaded ran,after.tape,suffix,effects]
  dsimp only
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) withinFee) 8⟩
  rw [answer]
  simp only [src,List.length_append,Nat.add_le_add_iff_left,expected,got]
  split <;> simp only [within,Option.map_some,Option.map_none,join]

end DirectedFlowCutGap.StreamFamilyAddressed
