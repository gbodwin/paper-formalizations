import DirectedFlowCutGap.PackedWordPairTable

/-! A reached physical heap can seed the existing measured builders. The
width bound tracks actual cells. Instructions without allocations leave that
bound and the cursor unchanged, even when they temporarily save a frame. -/
namespace DirectedFlowCutGap.ReusableAddressedHeap

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open PackedBooleanConstructor (heapBound_mono)

def Fits {C : ℕ} (s : BitState C) : Prop :=
  value s.next = s.heap.length ∧ s.Bounded s.records s.heap.length

private theorem reframe {C H : ℕ} {s : BitState C} (fits : s.Bounded H s.heap.length) :
    s.Bounded s.records s.heap.length :=
  ⟨le_rfl,fits.2⟩

private theorem allocated {C : ℕ} {s : BitState C} {c : Cell Bits}
    (old : Fits s) (cell : c.Bounded s.heap.length) (reg : Reg) (pc : Fin C) (events : List Event) :
    Fits (allocate s reg c pc events).state := by
  have grown := allocate_bounded old.2 cell reg pc events
  have literal : (allocate s reg c pc events).state.heap.length = s.heap.length+1 := by
    simp only [allocate,appendCell_value,List.length_append,List.length_singleton]
  refine ⟨?_,?_⟩
  · rw [literal]
    change value (increment true s.next).1 = s.heap.length+1
    simpa only [old.1,Bool.toNat_true] using (increment_spec true s.next).1
  · apply reframe
    rwa [literal]

theorem step {C : ℕ} {p : Program C} {s : BitState C} {r : Result Bits C}
    (before : Fits s) (taken : tick p s = some r) : Fits r.state := by
  obtain ⟨length,bounds⟩ := before
  cases code : p s.pc with
  | halt => simp [tick,code] at taken
  | move dst src pc =>
    simp only [tick,code,copiedWord,Option.some.injEq] at taken
    subst r
    exact ⟨length,reframe (replaceRegisters_bounded bounds
      (Registers.set_all bounds.2.2.2.1 dst (Registers.get_all bounds.2.2.2.1 src)) pc)⟩
  | make dst recipe pc =>
    simp only [tick,code,Option.some.injEq] at taken
    subst r
    exact allocated ⟨length,bounds⟩ (Recipe.bounded bounds.2.2.2.1 recipe) dst pc []
  | branch src n f t pair =>
    simp only [tick,code,copiedWord] at taken
    cases loaded : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [loaded] at taken
    | some cell =>
      simp only [loaded,Option.some.injEq] at taken
      subst r
      exact ⟨length,reframe (replaceRegisters_bounded bounds bounds.2.2.2.1 _)⟩
  | field dst src right pc =>
    simp only [tick,code,copiedWord] at taken
    cases loaded : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [loaded] at taken
    | some cell =>
      cases cell with
      | nil => simp [loaded] at taken
      | flag b => simp [loaded] at taken
      | pair a b =>
        have fields : a.length ≤ s.heap.length ∧ b.length ≤ s.heap.length := lookup_bounded bounds.2.2.1 loaded
        have field : (if right then b else a).length ≤ s.heap.length := by
          cases right <;> simp [fields]
        simp only [loaded,Option.some.injEq] at taken
        subst r
        exact ⟨length,reframe (replaceRegisters_bounded bounds
          (Registers.set_all bounds.2.2.2.1 dst field) pc)⟩
  | call entry continuation dst =>
    simp only [tick,code,copyRegisters_value,Option.some.injEq] at taken
    subst r
    exact ⟨length,reframe (call_bounded bounds entry continuation dst)⟩
  | ret result =>
    simp only [tick,code] at taken
    cases saved : s.stack with
    | nil => simp [saved] at taken
    | cons frame stack =>
      simp only [saved,copyRegisters_value,copiedWord,Option.some.injEq] at taken
      subst r
      exact ⟨length,reframe (return_bounded bounds saved result)⟩
  | request dst pc =>
    simp only [tick,code,Option.some.injEq] at taken
    subst r
    have previous : Fits ({s with source := s.source.tail} : BitState C) := ⟨length,bounds⟩
    exact allocated (c := .flag (s.source.headD false)) previous trivial dst pc _
  | emit src pc =>
    simp only [tick,code,copiedWord] at taken
    cases loaded : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [loaded] at taken
    | some cell =>
      cases cell with
      | nil => simp [loaded] at taken
      | pair a b => simp [loaded] at taken
      | flag b =>
        simp only [loaded,Option.some.injEq] at taken
        subst r
        exact ⟨length,reframe (replaceRegisters_bounded bounds bounds.2.2.2.1 _)⟩

theorem run {C t q : ℕ} {p : Program C} {s u : BitState C} {events : List Event}
    (execution : Run p t q s events u) (initial : Fits s) : Fits u := by
  induction execution with
  | done => exact initial
  | step tick _ ih => exact ih (step initial tick)

def seed {C : ℕ} (s : BitState C) (register : Reg) : PackedWordPairTable.Prepared :=
  ⟨s.heap,s.next,s.registers.get register,0⟩

theorem seed_spec {C : ℕ} {s : BitState C} (valid : Fits s) (register : Reg) :
    PackedWordPairTable.StateBound (seed s register) :=
  ⟨valid.1,valid.2.2.1,Registers.get_all valid.2.2.2.2.1 register,valid.2.2.2.1,Nat.zero_le _⟩

end DirectedFlowCutGap.ReusableAddressedHeap
