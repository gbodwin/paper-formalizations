import DirectedFlowCutGap.CachedReferenceHeap
import DirectedFlowCutGap.PackedWordPairTable

/-! Reuse the same prefix cache throughout literal metadata construction.
Every allocated record and the original reference-machine charge are retained. -/
namespace DirectedFlowCutGap.CachedWordPairTable

open BinaryArithmetic ImmutableReferenceSimulation

structure Prepared where
  store : CachedReferenceHeap.Store
  next : Bits
  root : Bits
  operations : ℕ

def freeze (s : Prepared) : PackedWordPairTable.Prepared :=
  ⟨s.store.cells.toList,s.next,s.root,s.operations⟩

def allocate (cell : Cell Bits) (s : Prepared) : Prepared :=
  let h := CachedReferenceHeap.append s.store cell
  let addr := EncodedSequenceAccess.copyBits s.next
  let advance := increment true s.next
  ⟨h.1,advance.1,addr.1,s.operations+h.2+addr.2+advance.2+32⟩

@[simp] theorem freeze_allocate (cell : Cell Bits) (s : Prepared) :
    freeze (allocate cell s)=PackedWordPairTable.allocate cell (freeze s) := by
  have heap := congrArg Prod.fst (CachedReferenceHeap.append_eq s.store cell)
  have paid := congrArg Prod.snd (CachedReferenceHeap.append_eq s.store cell)
  change (CachedReferenceHeap.append s.store cell).1.cells.toList=(appendCell s.store.cells.toList cell).1 at heap
  change (CachedReferenceHeap.append s.store cell).2=(appendCell s.store.cells.toList cell).2 at paid
  simp only [freeze,allocate,PackedWordPairTable.allocate,heap,paid]

def word : Bits → Prepared → Prepared
  | [],s => allocate .nil s
  | b::bs,s =>
    let t := word bs s
    let flag := allocate (.flag b) t
    allocate (.pair flag.root t.root) flag

@[simp] theorem freeze_word (digits : Bits) (s : Prepared) :
    freeze (word digits s)=PackedWordPairTable.word digits (freeze s) := by
  induction digits with
  | nil => exact freeze_allocate .nil s
  | cons b bs ih =>
    let tail := word bs s
    let flag := allocate (.flag b) tail
    have tailRoot : tail.root=(PackedWordPairTable.word bs (freeze s)).root :=
      congrArg PackedWordPairTable.Prepared.root ih
    have flagRoot : flag.root=(PackedWordPairTable.allocate (.flag b) (PackedWordPairTable.word bs (freeze s))).root :=
      congrArg PackedWordPairTable.Prepared.root ((freeze_allocate (.flag b) tail).trans
        (congrArg (PackedWordPairTable.allocate (.flag b)) ih))
    change freeze (allocate (.pair flag.root tail.root) flag)=_
    rw [freeze_allocate,flagRoot,tailRoot,freeze_allocate,ih]
    rfl

end DirectedFlowCutGap.CachedWordPairTable
