import DirectedFlowCutGap.StoredCountRead

/-! Install one packed family, count it and its bound word in place, and
return both words from the addressed store. Use only the allocated heap
size as the interpreter limit, without an input family count. -/
namespace DirectedFlowCutGap.StoredCountExecution
open ImmutableReferenceSimulation ImmutableReferenceTerminal BinaryArithmetic
open AddressedPackedStateImport (load load_spec loadedExtent loadedRecords importBudget)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)
open AddressedGuardedRun (execute)
open StoredCountProgram (program)
open StoredCountRead (Counts read_spec)
open StoredCountTrace (Ready terminal)
open StoredCountCost (instructions linear)

def gas (N : ℕ) := 40*N+9

def dispatch (s : BitState 48) : Option Counts × ℕ :=
  let N := s.heap.length
  match load s with
  | none => (none,8)
  | some built =>
    let run := execute program (gas N) built.1
    match run.1 with
    | none => (none,built.2+run.2+8)
    | some last =>
      let got := StoredCountRead.read N last
      (got.1,built.2+run.2+got.2+8)

def limit (N : ℕ) : ℕ :=
  let P := loadedRecords N N
  let E := loadedExtent N
  let t := gas N
  let cells := physicalLimit (N+1) N P E t
  let span := extentLimit (N+1) E t+3*(N+1+t)+11
  importBudget N N+(paidLimit 48 (N+1) N P E t+8*(t+1)+8)+
    StoredCountRead.limit N cells span (N+t)+8

theorem fits {n N : ℕ} (len : n ≤ N) : instructions n ≤ gas N := by
  have h := (linear n).1
  have bits : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold gas
  omega

attribute [local irreducible] program load loadedRecords loadedExtent importBudget
  paidLimit physicalLimit extentLimit execute StoredCountRead.read StoredCountRead.limit in
set_option maxHeartbeats 700000 in
theorem dispatch_spec {s : BitState 48} {N : ℕ} {xs : List ℕ} (bounded : s.Bounded (N+1) N)
    (size : s.heap.length = N) (ready : Ready s xs) (len : xs.length ≤ N) :
    (dispatch s).1 = some ⟨xs.length.bits,xs.length.size.bits,s.source⟩ ∧ (dispatch s).2 ≤ limit N := by
  obtain ⟨built,ran,rep,extent,space,prep⟩ := load_spec s bounded ready.2.1
  rw [size] at extent space prep
  obtain ⟨cost,out,r,halt,_,answer⟩ := terminal bounded ready
  rw [attempt_result] at halt
  have enough := fits len
  obtain ⟨last,after,hit,_,fee,cells,span⟩ :=
    AddressedGuardedRun.execute_spec r halt bounded built.1 rep extent _ enough (by simp)
  have done : (execute program (gas N) built.1).1 = some last := by
    simpa [GuardedReferenceExecution.requestCount] using hit
  have valid := (r.controlled bounded).1.mono (Nat.add_le_add_left enough _) (Nat.add_le_add_left enough _)
  have phys := cells.trans (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl space le_rfl enough)
  have pointer := span.mono (show extentLimit (N+1) (loadedExtent N) (instructions xs.length)+
      3*(N+1+instructions xs.length)+11 ≤ extentLimit (N+1) (loadedExtent N) (gas N)+3*(N+1+gas N)+11 by gcongr)
  have paid : (execute program (gas N) built.1).2 ≤
      paidLimit 48 (N+1) N (loadedRecords N N) (loadedExtent N) (gas N)+8*(gas N+1)+8 := by
    apply fee.trans
    gcongr
  obtain ⟨result,readFee⟩ := read_spec after valid pointer phys answer len
  simp only [dispatch,ran,size,done]
  exact ⟨result,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) readFee) 8⟩

open StoredWordFamily (pack pack_spec references)

def input (xs : List Bits) (source : Bits) : BitState 48 × ℕ :=
  let data := pack xs
  (⟨data.heap,data.next,⟨data.root,[],[],[]⟩,[],42,source⟩,data.operations+12)

def measure (xs : List Bits) (source : Bits) : Option Counts × ℕ :=
  let prepared := input xs source
  let run := dispatch prepared.1
  (run.1,prepared.2+run.2+8)

def cells (xs : List Bits) := 1+2*StoredFamilyPolynomial.size xs

def budget (N : ℕ) : ℕ := 64*N^3+12+limit N+8

attribute [local irreducible] dispatch limit pack in
theorem measure_spec (xs : List Bits) (source : Bits) :
    (measure xs source).1 = some ⟨xs.length.bits,xs.length.size.bits,source⟩ ∧
    (measure xs source).2 ≤ budget (cells xs) := by
  obtain ⟨bounded,table,length⟩ := pack_spec xs
  obtain ⟨refs,spine,count,_⟩ := references table
  have size : (pack xs).heap.length = cells xs := by
    unfold cells StoredFamilyPolynomial.size
    omega
  let s := (input xs source).1
  have valid : s.Bounded (cells xs+1) (cells xs) := by
    rw [← size]
    exact ⟨le_rfl,bounded.next_width,bounded.heap_bound,⟨bounded.root_width,Nat.zero_le _,
      Nat.zero_le _,Nat.zero_le _⟩,fun _ bad => by cases bad⟩
  have ready : Ready s refs := ⟨rfl,rfl,bounded.next_value,spine⟩
  obtain ⟨eq,paid⟩ := dispatch_spec valid size ready (by omega)
  rw [count] at eq
  have fee := bounded.charge
  rw [size] at fee
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right fee 12) paid) 8⟩

end DirectedFlowCutGap.StoredCountExecution
