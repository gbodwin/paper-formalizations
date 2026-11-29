import DirectedFlowCutGap.BinaryPayloadStore

/-! An immutable trie over normalized binary addresses, with the same
observations as the shadowing payload store. The counters cover address
comparison, normalization, node visits, node construction and word copies. -/
namespace DirectedFlowCutGap.BinaryPayloadTrie

open BinaryArithmetic EncodedSequenceAccess
open ImmutableReferenceSimulation (copiedWord copiedWordCost)

inductive Tree where
  | empty
  | node (entry : Option Bits) (zero one : Tree)
  deriving Repr

private def view : Tree → Option Bits × Tree × Tree
  | .empty => (none,.empty,.empty)
  | .node entry zero one => (entry,zero,one)

private def seek : Bits → Tree → Option Bits × ℕ
  | _, .empty => (none,1)
  | [], .node entry _ _ => (entry,2)
  | bit::rest, .node _ zero one =>
    let later := seek rest (if bit then one else zero)
    (later.1,later.2+6)

def Tree.lookup (t : Tree) (path : Bits) : Option Bits := (seek path t).1

@[simp] theorem Tree.lookup_empty (path : Bits) : Tree.empty.lookup path = none := by
  cases path <;> rfl

@[simp] theorem Tree.lookup_here (entry : Option Bits) (zero one : Tree) :
    (Tree.node entry zero one).lookup [] = entry := rfl

@[simp] theorem Tree.lookup_next (entry : Option Bits) (zero one : Tree) (b : Bool) (path : Bits) :
    (Tree.node entry zero one).lookup (b::path) = (if b then one else zero).lookup path := rfl

private def put (word : Bits) : Bits → Tree → Tree × ℕ
  | [], t =>
    let (_,zero,one) := view t
    (.node (some word) zero one,8)
  | false::rest, t =>
    let (entry,zero,one) := view t
    let later := put word rest zero
    (.node entry later.1 one,later.2+8)
  | true::rest, t =>
    let (entry,zero,one) := view t
    let later := put word rest one
    (.node entry zero later.1,later.2+8)

private theorem seek_paid (path : Bits) (t : Tree) : (seek path t).2 ≤ 6*path.length+2 := by
  induction path generalizing t with
  | nil => cases t <;> simp [seek]
  | cons b rest ih =>
    cases t with
    | empty => simp [seek]
    | node entry zero one =>
      cases b <;> simp only [seek,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
      · have h := ih zero
        omega
      · have h := ih one
        omega

private theorem put_paid (word path : Bits) (t : Tree) :
    (put word path t).2 = 8*(path.length+1) := by
  induction path generalizing t with
  | nil => cases t <;> rfl
  | cons b rest ih =>
    cases b <;> cases t <;> simp only [put,view,ih,List.length_cons] <;> omega

private theorem seek_put (word path query : Bits) (t : Tree) :
    (seek query (put word path t).1).1 =
      if query = path then some word else (seek query t).1 := by
  induction path generalizing t query with
  | nil =>
    cases query with
    | nil => cases t <;> rfl
    | cons b rest => cases b <;> cases t <;> simp [seek,put,view]
  | cons bit suffix ih =>
    cases query with
    | nil => cases bit <;> cases t <;> simp [seek,put,view]
    | cons b rest => cases bit <;> cases b <;> cases t <;> simp [seek,put,view,ih]

def Tree.insert (t : Tree) (path word : Bits) : Tree := (put word path t).1

def Tree.materialize (t : Tree) : Tree :=
  let (entry,zero,one) := view t
  .node entry zero one

@[simp] theorem Tree.materialize_empty : Tree.empty.materialize = .node none .empty .empty := rfl

@[simp] theorem Tree.materialize_node (entry : Option Bits) (zero one : Tree) :
    (Tree.node entry zero one).materialize = .node entry zero one := rfl

@[simp] theorem Tree.insert_materialize (t : Tree) (path word : Bits) :
    t.materialize.insert path word = t.insert path word := by
  cases t <;> cases path with
  | nil => rfl
  | cons bit rest => cases bit <;> rfl

@[simp] theorem Tree.insert_here (entry : Option Bits) (zero one : Tree) (word : Bits) :
    (Tree.node entry zero one).insert [] word = .node (some word) zero one := rfl

@[simp] theorem Tree.insert_left (entry : Option Bits) (zero one : Tree) (path word : Bits) :
    (Tree.node entry zero one).insert (false::path) word = .node entry (zero.insert path word) one := rfl

@[simp] theorem Tree.insert_right (entry : Option Bits) (zero one : Tree) (path word : Bits) :
    (Tree.node entry zero one).insert (true::path) word = .node entry zero (one.insert path word) := rfl

theorem Tree.lookup_insert (t : Tree) (path query word : Bits) :
    (t.insert path word).lookup query = if query = path then some word else t.lookup query :=
  seek_put word path query t

private theorem trim_eq_iff (a b : Bits) : (trim a).1 = (trim b).1 ↔ value a = value b := by
  obtain ⟨an,av,_,_⟩ := trim_spec a
  obtain ⟨bn,bv,_,_⟩ := trim_spec b
  constructor
  · intro equal
    simpa only [av,bv] using congrArg value equal
  · intro equal
    rw [← normal_bits an,← normal_bits bn,av,bv,equal]

structure Store where
  next : Bits
  tree : Tree
  deriving Repr

def read (s : Store) (address : Bits) : Option Bits × ℕ :=
  let key := trim address
  let fetched := seek key.1 s.tree
  match fetched.1 with
  | none => (none,key.2+fetched.2+3)
  | some word =>
    let saved := copyBits word
    (some saved.1,key.2+fetched.2+saved.2+3)

private theorem read_value (s : Store) (address : Bits) :
    (read s address).1 = (seek (trim address).1 s.tree).1 := by
  unfold read
  dsimp only
  split <;> simp_all

theorem read_key (s : Store) (address : Bits) :
    (read s address).1 = s.tree.lookup (trim address).1 := read_value s address

private def fromSlots : List BinaryPayloadStore.Slot → Tree
  | [] => .empty
  | s::rest => (put s.payload (trim s.address).1 (fromSlots rest)).1

def ofStore (s : BinaryPayloadStore.Store) : Store := ⟨s.next,fromSlots s.slots⟩

theorem ofStore_empty (next : Bits) : (ofStore ⟨next,[]⟩).tree = .empty := rfl

theorem ofStore_cons (next : Bits) (slot : BinaryPayloadStore.Slot) (tail : List BinaryPayloadStore.Slot) :
    (ofStore ⟨next,slot::tail⟩).tree =
      (ofStore ⟨next,tail⟩).tree.insert (trim slot.address).1 slot.payload := rfl

def slotsSize (slots : List BinaryPayloadStore.Slot) : ℕ :=
  (slots.map fun s => s.address.length+s.payload.length+1).sum

private def fromSlotsPaid : List BinaryPayloadStore.Slot → Tree × ℕ
  | [] => (.empty,1)
  | slot::tail =>
    let previous := fromSlotsPaid tail
    let key := trim slot.address
    let data := copyBits slot.payload
    let updated := put data.1 key.1 previous.1
    (updated.1,previous.2+key.2+data.2+updated.2+12)

private theorem fromSlotsPaid_spec (slots : List BinaryPayloadStore.Slot) :
    (fromSlotsPaid slots).1 = fromSlots slots ∧ (fromSlotsPaid slots).2 ≤ 32*slotsSize slots+1 := by
  induction slots with
  | nil => exact ⟨rfl,by decide⟩
  | cons slot rest ih =>
    have keyWidth := (trim_spec slot.address).2.2.1
    have keyFee := (trim_spec slot.address).2.2.2
    have tailFee := ih.2
    unfold slotsSize at tailFee
    refine ⟨by simp [fromSlotsPaid,fromSlots,copiedWord,ih.1],?_⟩
    simp only [fromSlotsPaid,slotsSize,List.map_cons,List.sum_cons,copiedWordCost,put_paid]
    omega

def migrationSize (s : BinaryPayloadStore.Store) : ℕ := slotsSize s.slots+s.next.length+1

/-- Rebuild once in oldest-to-newest order and pay for each stored key and
payload, keeping the original padded logical extent. -/
def ofStorePaid (s : BinaryPayloadStore.Store) : Store × ℕ :=
  let tree := fromSlotsPaid s.slots
  let extent := copyBits s.next
  (⟨extent.1,tree.1⟩,tree.2+extent.2+8)

theorem ofStorePaid_spec (s : BinaryPayloadStore.Store) :
    (ofStorePaid s).1 = ofStore s ∧ (ofStorePaid s).2 ≤ 32*migrationSize s := by
  have converted := fromSlotsPaid_spec s.slots
  refine ⟨by simp [ofStorePaid,ofStore,copiedWord,converted.1],?_⟩
  simp only [ofStorePaid,copiedWordCost,migrationSize]
  omega

def Store.Represents (s : Store) (reference : BinaryPayloadStore.Store) : Prop :=
  s.next = reference.next ∧
    ∀ address, (read s address).1 = (BinaryPayloadStore.read address reference.slots).1

theorem ofStore_represents (s : BinaryPayloadStore.Store) : (ofStore s).Represents s := by
  refine ⟨rfl,fun address => ?_⟩
  rw [read_value,BinaryPayloadStore.read_value]
  change (seek (trim address).1 (fromSlots s.slots)).1 = _
  induction s.slots with
  | nil => cases (trim address).1 <;> rfl
  | cons slot rest ih =>
    simp only [fromSlots,seek_put,trim_eq_iff,ih,BinaryPayloadStore.observe]
    exact if_congr eq_comm rfl rfl

def readBudget {R : Type*} [Semiring R] (B W : R) : R := 14*B+4*W+7

theorem read_paid (s : Store) (address : Bits) {B W : ℕ}
    (within : address.length ≤ B) (fits : ∀ x, (read s address).1 = some x → x.length ≤ W) :
    (read s address).2 ≤ readBudget B W := by
  obtain ⟨_,_,keyWidth,keyPaid⟩ := trim_spec address
  have scan := seek_paid (trim address).1 s.tree
  have copied (word : Bits) (found : (seek (trim address).1 s.tree).1 = some word) :
      (copyBits word).2 ≤ 4*W+1 := by
    rw [copiedWordCost]
    have width := fits word ((read_value s address).trans found)
    omega
  unfold read readBudget
  dsimp only
  split
  · omega
  · rename_i word found
    have copy := copied word found
    omega

theorem read_paid_of_represents {s : Store} {reference : BinaryPayloadStore.Store}
    (same : s.Represents reference) (address : Bits) {B W : ℕ} (within : address.length ≤ B)
    (fits : ∀ slot ∈ reference.slots, slot.payload.length ≤ W) :
    (read s address).2 ≤ readBudget B W := by
  apply read_paid s address within
  intro word found
  exact BinaryPayloadStore.found_word_fits address reference.slots word
    ((same.2 address).symm.trans found) fits

def allocate (s : Store) (count : Bits) : (Store × Bits) × ℕ :=
  let extent := addCanonical s.next count
  let base := copyBits s.next
  ((⟨extent.1,s.tree⟩,base.1),extent.2+base.2+4)

theorem allocate_refines {s : Store} {reference : BinaryPayloadStore.Store}
    (same : s.Represents reference) (count : Bits) :
    (allocate s count).1.1.Represents (BinaryPayloadStore.allocate reference count).1.1 ∧
      (allocate s count).1.2 = (BinaryPayloadStore.allocate reference count).1.2 ∧
      (allocate s count).2 = (BinaryPayloadStore.allocate reference count).2 := by
  obtain ⟨next,reads⟩ := same
  refine ⟨⟨?_,reads⟩,?_,?_⟩ <;> simp [allocate,BinaryPayloadStore.allocate,next]

def write (s : Store) (address word : Bits) : Option Store × ℕ :=
  let test := BinaryArithmetic.compare address s.next
  if test.less then
    let key := trim address
    let saved := copyBits word
    let updated := put saved.1 key.1 s.tree
    (some ⟨s.next,updated.1⟩,test.steps+key.2+saved.2+updated.2+5)
  else (none,test.steps+4)

theorem write_value (s : Store) (address word : Bits) :
    (write s address word).1 = if value address < value s.next then
      some ⟨s.next,s.tree.insert (trim address).1 word⟩ else none := by
  have comparison := (compare_spec address s.next).1
  by_cases inside : value address < value s.next
  · simp [write,comparison.mpr inside,inside,Tree.insert]
  · rw [write,ite_eq_right (comparison.not.mpr inside),ite_eq_right inside]

theorem write_refines {s : Store} {reference : BinaryPayloadStore.Store}
    (same : s.Represents reference) (address word : Bits) :
    Option.Rel Store.Represents
      (write s address word).1 (BinaryPayloadStore.write reference address word).1 := by
  obtain ⟨next,reads⟩ := same
  have test := (compare_spec address s.next).1
  by_cases inside : value address < value s.next
  · rw [write,ite_eq_left (test.mpr inside),BinaryPayloadStore.write_value,← next,ite_eq_left inside]
    apply Option.Rel.some
    refine ⟨rfl,?_⟩
    intro query
    rw [read_value,BinaryPayloadStore.read_value]
    change (seek (trim query).1 (put (copyBits word).1 (trim address).1 s.tree).1).1 = _
    have prior := (read_value s query).symm.trans
      ((reads query).trans (BinaryPayloadStore.read_value query reference.slots))
    simp only [seek_put,copiedWord,trim_eq_iff,prior,BinaryPayloadStore.observe]
    exact if_congr eq_comm rfl rfl
  · rw [write,ite_eq_right (test.not.mpr inside),BinaryPayloadStore.write_value,← next,ite_eq_right inside]
    exact Option.Rel.none

def writeBudget {R : Type*} [Semiring R] (B W : R) : R := 32*(B+1)+4*W+8

theorem write_paid (s : Store) (address word : Bits) {B W : ℕ}
    (next : s.next.length ≤ B) (index : address.length ≤ B) (fits : word.length ≤ W) :
    (write s address word).2 ≤ writeBudget B W := by
  have cmp := (compare_spec address s.next).2.2.trans
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (max_le index next) 1))
  obtain ⟨_,_,keyWidth,keyPaid⟩ := trim_spec address
  unfold write writeBudget
  dsimp only
  split
  · rw [keyPaid,copiedWordCost,put_paid]
    omega
  · omega

end DirectedFlowCutGap.BinaryPayloadTrie
