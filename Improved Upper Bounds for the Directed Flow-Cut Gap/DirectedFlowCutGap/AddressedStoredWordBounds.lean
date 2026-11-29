import DirectedFlowCutGap.AddressedCachedHeapOperands

/-! A finite represented word cannot revisit a spine address. This supplies
read fuel directly from the literal heap size, including on shared heaps. -/
namespace DirectedFlowCutGap.AddressedStoredWordBounds

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open PayloadTrieReadProgram (Entry Trie)

theorem unique {heap : NaturalHeap} {root : ℕ} {a b : Bits}
    (left : BoolList heap root a) (right : BoolList heap root b) : a = b := by
  induction left generalizing b with
  | nil last =>
    cases right with
    | nil => rfl
    | cons link _ _ => rw [last] at link; cases link
  | cons link flag rest ih =>
    cases right with
    | nil last => rw [link] at last; cases last
    | cons next nextFlag nextRest =>
      have pair := Cell.pair.inj (Option.some.inj (link.symm.trans next))
      rcases pair with ⟨sameHead,sameTail⟩
      cases sameHead
      cases sameTail
      have bit := Cell.flag.inj (Option.some.inj (flag.symm.trans nextFlag))
      cases bit
      exact congrArg (List.cons _) (ih nextRest)

private theorem seen {heap : NaturalHeap} {root : ℕ} {word : Bits} (stored : BoolList heap root word) :
    ∃ indices : List ℕ, indices.Nodup ∧ indices.length = word.length+1 ∧
      ∀ i ∈ indices, i < heap.length ∧ ∃ suffix, suffix.length ≤ word.length ∧ BoolList heap i suffix := by
  induction stored with
  | @nil root last =>
    have present : root < heap.length := (List.getElem?_eq_some_iff.mp last).choose
    exact ⟨[root],by simp,rfl,fun i mem => by
      have same : i = root := List.mem_singleton.mp mem
      subst i
      exact ⟨present,[],le_rfl,.nil last⟩⟩
  | @cons root head tail bit word link flag rest ih =>
    obtain ⟨indices,disjoint,size,found⟩ := ih
    have present : root < heap.length := (List.getElem?_eq_some_iff.mp link).choose
    have whole : BoolList heap root (bit::word) := .cons link flag rest
    have fresh : root ∉ indices := by
      intro there
      obtain ⟨_,suffix,small,seenWord⟩ := found root there
      rw [← unique whole seenWord] at small
      simp only [List.length_cons] at small
      omega
    refine ⟨root::indices,List.nodup_cons.mpr ⟨fresh,disjoint⟩,?_,?_⟩
    · simp only [List.length_cons,size]
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | previous
      · exact ⟨present,bit::word,le_rfl,whole⟩
      · obtain ⟨inside,suffix,width,observed⟩ := found i previous
        exact ⟨inside,suffix,width.trans (by simp),observed⟩

theorem length_lt {heap : NaturalHeap} {root : ℕ} {word : Bits} (stored : BoolList heap root word) :
    word.length < heap.length := by
  obtain ⟨indices,nodup,length,observed⟩ := seen stored
  have subset : indices.toFinset ⊆ Finset.range heap.length := by
    intro i found
    exact Finset.mem_range.mpr (observed i (List.mem_toFinset.mp found)).1
  have ordered := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup nodup,Finset.card_range,length] at ordered
  omega

private theorem entry_width {heap : NaturalHeap} {root : ℕ} {word : Option Bits}
    (rep : Entry heap root word) : (word.getD []).length ≤ heap.length := by
  cases rep with
  | empty => exact Nat.zero_le _
  | word _ data => exact (length_lt data).le

theorem lookup_width {heap : NaturalHeap} {root : ℕ} {tree : BinaryPayloadTrie.Tree}
    (rep : Trie heap root tree) (key : Bits) : ((tree.lookup key).getD []).length ≤ heap.length := by
  induction rep generalizing key with
  | empty =>
    cases key <;> exact Nat.zero_le _
  | node _ _ entry _ _ l r =>
    cases key with
    | nil => exact entry_width entry
    | cons b bits =>
      cases b
      · exact l bits
      · exact r bits

theorem operand_widths {C : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (tree : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base)) :
    (PreparedLegacyReserveBlock.encodeCount cache.cells.size).1.length ≤ prior.heap.length ∧
    (cache.cellPrefix[cache.cells.size]?.getD 0).bits.length ≤ prior.heap.length ∧
    (cache.countPrefix[cache.cells.size]?.getD 0).bits.length ≤ prior.heap.length := by
  have width (key word : Bits) (stored : BinaryPayloadStore.observe (value key) legacy.slots = some word) :
      word.length ≤ prior.heap.length := by
    have received := lookup_width tree (trim key).1
    rw [← BinaryPayloadTrie.read_key,same.2,BinaryPayloadStore.read_value,stored] at received
    change word.length ≤ (eraseHeap prior.heap).length at received
    simpa only [eraseHeap,List.length_map] using received
  have ⟨n,p,a⟩ := AddressedCachedHeapOperands.positions base legacy cache layout
  exact ⟨width base _ n,width _ _ p,width _ _ a⟩

end DirectedFlowCutGap.AddressedStoredWordBounds
