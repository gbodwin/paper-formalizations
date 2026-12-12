import DirectedFlowCutGap.StoredFamilyOutput

/-! Full stored-word query from literal lists through import, addressed
execution and payload readback. Execution fuel and read fuel are explicit
limits. The returned data are obtained from the final machine. -/
namespace DirectedFlowCutGap.StoredFamilyQuery
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedPackedStateImport (load load_spec loadedExtent loadedRecords importBudget)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)
open AddressedGuardedRun (execute)
open StoredFamilyProgram (program)
open StoredFamilyTrace (budget)
open StoredWordFamily (prepare prepare_spec cells)
open StoredFamilyOutput (read read_spec retained word_length)

def dispatch (s : BitState 64) (count width digits : ℕ) : Option (Bits × Bits) × ℕ :=
  match load s with
  | none => (none,8)
  | some built =>
    let run := execute program (budget count width) built.1
    match run.1 with
    | none => (none,built.2+run.2+8)
    | some last =>
      let got := read digits last
      (got.1,built.2+run.2+got.2+8)

def limit (N count width digits : ℕ) : ℕ :=
  let P := loadedRecords N N
  let E := loadedExtent N
  let steps := budget count width
  let records := physicalLimit (N+1) N P E steps
  let extent := extentLimit (N+1) E steps+3*(N+1+steps)+11
  importBudget N N+StoredFamilyAddressed.limit (N+1) N P E count width+
    StoredFamilyOutput.budget digits records extent (N+steps)+8

attribute [local irreducible] load loadedRecords loadedExtent importBudget program
  paidLimit physicalLimit extentLimit StoredFamilyOutput.budget execute StoredFamilyOutput.read in
set_option maxHeartbeats 600000 in
theorem dispatch_spec {s : BitState 64} {N p width digits : ℕ} {xs : List ℕ} {w x : Bits}
    (bounded : s.Bounded (N+1) N) (size : s.heap.length = N)
    (ready : StoredFamilyMachine.Loaded s w xs) (within : xs[value w]? = some p)
    (stored : BooleanTableRead.BoolList (eraseState s).heap p x)
    (cap : w.length ≤ width) (len : x.length ≤ digits) :
    (dispatch s xs.length width digits).1 = some (x,s.source) ∧
    (dispatch s xs.length width digits).2 ≤ limit N xs.length width digits := by
  obtain ⟨built,ran,rep,extent,space,prep⟩ := load_spec s bounded ready.2.1
  rw [size] at extent space prep
  obtain ⟨out,last,after,same,result,valid,fee,records,pointer⟩ :=
    StoredFamilyAddressed.realize bounded ready within cap built.1 rep extent
  have physical := records.trans
    (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl space le_rfl le_rfl)
  have paid : (execute program (budget xs.length width) built.1).2 ≤
      StoredFamilyAddressed.limit (N+1) N (loadedRecords N N) (loadedExtent N) xs.length width := by
    apply fee.trans
    unfold StoredFamilyAddressed.limit
    dsimp only
    gcongr
  obtain ⟨answer,outFee⟩ := read_spec after valid pointer physical (retained result stored) len
  rw [result.2.1] at answer
  simp only [dispatch,ran,same]
  exact ⟨answer,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) outFee) 8⟩

def query (xs : List Bits) (key source : Bits) : Option (Bits × Bits) × ℕ :=
  let input := prepare xs key source
  let found := dispatch input.1 xs.length key.length input.1.heap.length
  (found.1,input.2+found.2+8)

def cost (N count width : ℕ) : ℕ :=
  64*N^3+16+limit N count width N+8

attribute [local irreducible] dispatch limit prepare in
theorem query_spec {xs : List Bits} {key x : Bits} (source : Bits)
    (within : xs[value key]? = some x) :
    (query xs key source).1 = some (x,source) ∧
    (query xs key source).2 ≤ cost (cells xs key) xs.length key.length := by
  obtain ⟨bounded,size,prep,tape,refs,ready,count,contents⟩ := prepare_spec xs key source
  obtain ⟨r,found,stored⟩ := contents _ _ within
  have length : x.length ≤ cells xs key := by
    have := word_length within
    unfold cells
    omega
  obtain ⟨result,paid⟩ := dispatch_spec bounded size ready found stored le_rfl length
  rw [count,tape] at result
  rw [count] at paid
  simp only [query,size]
  exact ⟨result,Nat.add_le_add_right (Nat.add_le_add prep paid) 8⟩

end DirectedFlowCutGap.StoredFamilyQuery
