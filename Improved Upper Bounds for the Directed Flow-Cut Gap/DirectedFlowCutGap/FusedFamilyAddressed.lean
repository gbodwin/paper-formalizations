import DirectedFlowCutGap.FusedFamilyMachine

/-! Guard the actual physical requests before reading the chosen payload.
On a too-short tape the execution still pays for its complete trace. -/
namespace DirectedFlowCutGap.FusedFamilyAddressed
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open BooleanTableRead (BoolList)
open AddressedCachedController (Machine Represents ExtentWithin)
open AddressedCachedTableRead (word word_metered queryCells queryWork)
open AddressedPackedStateImport (load load_spec loadedExtent loadedRecords importBudget)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)
open AddressedGuardedRun (execute)
open StoredCountExecution (cells)
open FusedFamilyProgram (program)
open FusedFamilyRejection (result)
open FusedFamilyTrace (gas)
open FusedFamilyMachine (input ready terminal preparation)
open FusedFamilySemantics (expected)

def read (cap : ℕ) (m : Machine 169) : Option (Bits × Bits) × ℕ :=
  match word m.base (cap+1) m.physical m.registers.d with
  | none => (none,8)
  | some found => (some (found.data,found.state.source),found.operations+8)

def budget (cap P E B : ℕ) : ℕ :=
  2*(cap+1)*queryWork (P+2*(cap+1)*queryCells E B) E B+8

theorem read_spec {H B E P cap : ℕ} {m : Machine 169} {s : BitState 169} {x : Bits}
    (rep : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWithin m E)
    (size : m.physical.records ≤ P)
    (bits : BoolList (eraseState s).heap (eraseState s).registers.d x) (len : x.length ≤ cap) :
    (read cap m).1 = some (x,s.source) ∧ (read cap m).2 ≤ budget cap P E B := by
  have ptr : value m.registers.d = (eraseState s).registers.d := by rw [rep.registers]; rfl
  have width : m.registers.d.length ≤ B := by rw [rep.registers]; exact bounded.2.2.2.1.2.2.2
  have store : BoolList (eraseHeap s.heap) (eraseState s).registers.d x := bits
  obtain ⟨got,ran,eq,kept,_,_,paid⟩ := word_metered store m.base (cap+1) (Nat.lt_succ_of_le len)
    m.physical m.registers.d ptr rep.store bounded.2.2.1 extent.base width
    (Nat.add_le_add_right size (2*(cap+1)*queryCells E B))
  simp only [read,ran,eq,kept.tape,rep.tape]
  exact ⟨trivial,Nat.add_le_add_right paid 8⟩

def dispatch (s : BitState 169) : Option (Bits × Bits) × ℕ :=
  let N := s.heap.length
  match load s with
  | none => (none,8)
  | some built =>
    let run := execute program (gas N) built.1
    match run.1 with
    | none => (none,built.2+run.2+8)
    | some last =>
      let got := read N last
      (got.1,built.2+run.2+got.2+8)

def limit (N : ℕ) : ℕ :=
  let P := loadedRecords N N
  let E := loadedExtent N
  let t := gas N
  let records := physicalLimit (N+1) N P E t
  let span := extentLimit (N+1) E t+3*(N+1+t)+11
  importBudget N N+(paidLimit 169 (N+1) N P E t+8*(t+1)+8)+
    budget N records span (N+t)+8

attribute [local irreducible] program load loadedRecords loadedExtent importBudget input
  paidLimit physicalLimit extentLimit execute FusedFamilyAddressed.read budget in
set_option maxHeartbeats 850000 in
theorem dispatch_spec {xs : List Bits} {tape x : Bits}
    (within : xs[value (result xs.length tape).index]? = some x) :
    let s := (input xs tape).1
    (dispatch s).1 = expected xs tape ∧ (dispatch s).2 ≤ limit (cells xs) := by
  let N := cells xs
  let s := (input xs tape).1
  let got := result xs.length tape
  obtain ⟨bounded,size,_,_,quiet,_⟩ := ready xs tape
  obtain ⟨built,ran,rep,extent,space,prep⟩ := load_spec s bounded quiet
  rw [show s.heap.length = N from size] at extent space prep
  obtain ⟨t,q,out,enough,r,halt,_,suffix,stored⟩ := terminal within
  rw [attempt_result] at halt
  obtain ⟨last,after,hit,_,fee,records,span⟩ :=
    AddressedGuardedRun.execute_spec r halt bounded built.1 rep extent _ enough
      (AddressedGuardedRun.trace_events_le r)
  rw [GuardedReferenceExecution.count_reads] at hit
  have tape_eq : s.source = tape := (show (input xs tape).1.source = tape from by
    unfold input; rfl)
  change (execute program (gas N) built.1).1 = (if got.requests.length ≤ s.source.length then some last else none) at hit
  rw [tape_eq] at hit
  have paid : (execute program (gas N) built.1).2 ≤
      paidLimit 169 (N+1) N (loadedRecords N N) (loadedExtent N) (gas N)+8*(gas N+1)+8 := by
    apply fee.trans
    gcongr
  have valid := (r.controlled bounded).1.mono (Nat.add_le_add_left enough _) (Nat.add_le_add_left enough _)
  have phys := records.trans (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl space le_rfl enough)
  have pointer := span.mono (show extentLimit (N+1) (loadedExtent N) t+
      3*(N+1+t)+11 ≤ extentLimit (N+1) (loadedExtent N) (gas N)+3*(N+1+gas N)+11 by gcongr)
  have len : x.length ≤ N := by
    have bound := StoredFamilyOutput.word_length within
    unfold N cells StoredFamilyPolynomial.size
    omega
  change (dispatch s).1 = expected xs tape ∧ (dispatch s).2 ≤ limit N
  have sz : s.heap.length = N := size
  by_cases ok : got.requests.length ≤ tape.length
  · rw [ite_eq_left ok] at hit
    obtain ⟨answer,readFee⟩ := read_spec after valid pointer phys stored len
    rw [suffix] at answer
    simp only [dispatch,sz,ran,hit,expected,show (result xs.length tape).requests.length ≤ tape.length from ok,
      ite_true,within,Option.map_some]
    exact ⟨answer,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) readFee) 8⟩
  · rw [ite_eq_right ok] at hit
    simp only [dispatch,sz,ran,hit,expected,show ¬ (result xs.length tape).requests.length ≤ tape.length from ok,
      ite_false,limit]
    exact ⟨trivial,Nat.add_le_add_right ((Nat.add_le_add prep paid).trans (Nat.le_add_right _ _)) 8⟩

end DirectedFlowCutGap.FusedFamilyAddressed
