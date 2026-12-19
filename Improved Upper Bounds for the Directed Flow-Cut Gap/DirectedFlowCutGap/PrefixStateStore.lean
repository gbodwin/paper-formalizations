import DirectedFlowCutGap.BinaryPayloadStore

/-! A fresh two-slot store for the remaining binary counter and
the consumed random prefix. Both words are copied into the store
and retrieved through binary address comparisons. -/
namespace DirectedFlowCutGap.PrefixStateStore
open BinaryArithmetic (Bits value)
open BinaryPayloadStore (Store allocate allocate_paid write read write_value read_value
  write_paid read_paid observe readBudget)

def empty : Store := ⟨[],[]⟩

def save (fuel seen : Bits) : Store × ℕ :=
  let a := allocate empty [false,true]
  let b := write a.1.1 [] fuel
  let c := write (b.1.getD empty) [true] seen
  (c.1.getD empty, a.2 + b.2 + c.2 + 12)

def restore (s : Store) : (Bits × Bits) × ℕ :=
  let x := read [] s.slots
  let y := read [true] s.slots
  ((x.1.getD [],y.1.getD []),x.2+y.2+8)

def snapshot (fuel seen : Bits) : Store :=
  ⟨[false,true],[⟨[true],seen⟩,⟨[],fuel⟩]⟩

theorem stored (fuel seen : Bits) : (save fuel seen).1 = snapshot fuel seen := by
  have first : (allocate empty [false,true]).1.1 = (⟨[false,true],[]⟩ : Store) := rfl
  simp only [save,first,write_value]
  rfl

theorem loaded (fuel seen : Bits) :
    (restore (snapshot fuel seen)).1 = (fuel,seen) := by
  simp only [restore,read_value,snapshot]
  rfl

theorem valid (fuel seen : Bits) :
    (save fuel seen).1.Valid ∧ (save fuel seen).1.slots.length = 2 ∧
    value (save fuel seen).1.next = 2 := by
  rw [stored]
  refine ⟨?_,rfl,rfl⟩
  intro slot mem
  simp only [snapshot,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp only [snapshot] <;> decide

def bound {R : Type*} [Semiring R] (w n : R) := 32*(w+n)+1024

theorem paid (fuel seen : Bits) {W N : ℕ} (fw : fuel.length ≤ W) (sw : seen.length ≤ N) :
    (save fuel seen).2 + (restore (save fuel seen).1).2 ≤ bound W N := by
  let s : Store := ⟨[false,true],[]⟩
  let t : Store := ⟨[false,true],[⟨[],fuel⟩]⟩
  have first : (allocate empty [false,true]).1.1 = s := rfl
  have second : (write s [] fuel).1 = some t := by rw [write_value]; rfl
  have alloc := allocate_paid empty [false,true] (B:=2) (by decide) (by decide)
  have w₁ := write_paid s [] fuel (B:=2) (by exact le_rfl) (by decide) fw
  have w₂ := write_paid t [true] seen (B:=2) (by exact le_rfl) (by decide) sw
  have fit : ∀ slot ∈ (snapshot fuel seen).slots,
      slot.address.length ≤ 2 ∧ slot.payload.length ≤ W+N := by
    intro slot mem
    simp only [snapshot,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp only [List.length_cons,List.length_nil] <;> omega
  have r₁ := read_paid [] _ (by decide : ([] : Bits).length ≤ 2) fit
  have r₂ := read_paid [true] _ (by decide : ([true] : Bits).length ≤ 2) fit
  rw [stored]
  simp only [save,first,second,Option.getD_some,restore,bound]
  change _ ≤ readBudget 2 2 (W+N) at r₁ r₂
  unfold readBudget at r₁ r₂
  omega

end DirectedFlowCutGap.PrefixStateStore
