import DirectedFlowCutGap.PaidIndexedPackedRom

/-! Reserve one recorded fetch per instruction during indexed table
preparation, separately from every reached fetch in the old ledger. -/
namespace DirectedFlowCutGap.ReservedFetchTable
open DispatchCore (Instruction Run)
open CachedCopiedDispatch (ProgramBank fetch)
open PhysicalCoverAccess (Read)
open BinaryArithmetic (Bits)
variable {slots : ℕ} {table : Vector (Instruction slots) slots}

/-- The vector of records and recorded fetch costs used by the long-fuel branch. -/
def cells (bank : ProgramBank table) : Vector (Instruction slots × ℕ) slots :=
  Vector.ofFn (fetch bank)

def setup (bank : ProgramBank table) (fuel : ℕ) : ℕ :=
  if fuel ≤ slots then 4 else
    let entries := cells bank
    (∑ i : Fin slots, (entries[i.val].2 + 4)) + 4

def reserve (slots : ℕ) : ℕ := slots * (BitProgramTable.fetchBudget slots + 4) + 4

theorem cell (bank : ProgramBank table) (i : Fin slots) :
    (cells bank)[i.val] = BitProgramTable.fetch table i := by
  simpa only [cells,Vector.getElem_ofFn] using CachedCopiedDispatch.fetch_eq bank i

theorem setup_le (bank : ProgramBank table) (fuel : ℕ) : setup bank fuel ≤ reserve slots := by
  unfold setup reserve
  split
  · exact Nat.le_add_left ..
  · dsimp only
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin slots, (BitProgramTable.fetchBudget slots + 4) := by
        apply Finset.sum_le_sum
        intro i _
        rw [cell bank i]
        exact Nat.add_le_add_right (BitProgramTable.fetch_work table i) 4
      _ = _ := by simp

def add (base : CheckedCanonicalValidated.RomDriver) (fee : ℕ)
    (threshold fuel : ℕ) (input : Bits) : Read (Run 13384) :=
  let prior := base threshold fuel input
  (prior.1,fee + prior.2)

private theorem add_spec (base reference : CheckedCanonicalValidated.RomDriver)
    (price fee : ℕ) (agree : ∀ t f b, base t f b = ((reference t f b).1,price + (reference t f b).2)) :
    ∀ t f b, add base fee t f b = ((reference t f b).1,(fee+price) + (reference t f b).2) := by
  intro threshold fuel input
  simp only [add,agree threshold fuel input,Nat.add_assoc]

private theorem add_covers (base : CheckedCanonicalValidated.RomDriver)
    (fee : ℕ) (threshold fuel : ℕ) (input : Bits)
    (amount : ℕ) (paid : amount ≤ fee) :
    (add base fee threshold fuel input).1 = (base threshold fuel input).1 ∧
    amount + (base threshold fuel input).2 ≤ (add base fee threshold fuel input).2 :=
  ⟨rfl,Nat.add_le_add_right paid _⟩

/-- Reserve the same amount even on short runs and failed ROM parsing. -/
def run := add PaidIndexedPackedRom.run (reserve 13384)

theorem covers (threshold fuel : ℕ) (input : Bits)
    {rows : Vector (Instruction 13384) 13384} (bank : ProgramBank rows) :
    (run threshold fuel input).1 = (PaidIndexedPackedRom.run threshold fuel input).1 ∧
    setup bank fuel + (PaidIndexedPackedRom.run threshold fuel input).2 ≤ (run threshold fuel input).2 :=
  add_covers PaidIndexedPackedRom.run (reserve 13384) threshold fuel input (setup bank fuel) (setup_le bank fuel)

theorem driver : CheckedCanonicalValidated.RomDriverSpec run (reserve 13384 + 1820943) :=
  add_spec PaidIndexedPackedRom.run CanonicalInstructionRom.run 1820943
    (reserve 13384) PaidIndexedPackedRom.driverSpec

end DirectedFlowCutGap.ReservedFetchTable
